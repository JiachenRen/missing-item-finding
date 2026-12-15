import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice

/-! Weighted pruning for one-word updates. An address consists of a root
and a string of octal digits. Dividing by eight removes one digit.
We also project through the root to keep the weighting uniform. -/
namespace MissingItems.Wide
open Finset

def up (A : Finset ℕ) := A.image fun x => x / 8
def branch (A : Finset ℕ) := A.biUnion fun x => Ico (8*x) (8*x+8)
def before (A B : Finset ℕ) := ∀ a ∈ A, ∀ b ∈ B, a ≤ b

def price : ℕ → Finset ℕ → ℕ
  | 0, A => A.card
  | d+1, A => A.card + 2 * price d (up A)

def tops (d : ℕ) (A : Finset ℕ) := A.image fun x => x / 8^d

variable {A B C E U : Finset ℕ} {d s t : ℕ}

theorem up_mono (h : A ⊆ B) : up A ⊆ up B := image_mono _ h

theorem up_union (A B : Finset ℕ) : up (A ∪ B) = up A ∪ up B := image_union _ _

theorem before.upward (h : before A B) : before (up A) (up B) := by
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  exact Nat.div_le_div_right (h x hx y hy)

theorem before.shared (h : before A B) : A.card + B.card ≤ (A ∪ B).card + 1 := by
  rw [← card_union_add_card_inter A B]
  apply Nat.add_le_add_left
  apply card_le_one.mpr
  intro x hx y hy
  exact Nat.le_antisymm (h x (mem_inter.mp hx).1 y (mem_inter.mp hy).2)
    (h y (mem_inter.mp hy).1 x (mem_inter.mp hx).2)

theorem before.join (h : before A C) (k : before B C) : before (A ∪ B) C := by
  intro x hx
  rcases mem_union.mp hx with a|b
  · exact h x a
  · exact k x b

theorem before.restrict (h : before A B) (k : C ⊆ B) : before A C :=
  fun x a y b => h x a y (k b)

theorem price_mono (h : A ⊆ B) (d : ℕ) : price d A ≤ price d B := by
  induction d generalizing A B with
  | zero => exact card_le_card h
  | succ d ih =>
    simp only [price]
    exact Nat.add_le_add (card_le_card h) (Nat.mul_le_mul_left _ (ih (up_mono h)))

theorem price_step (d : ℕ) (A : Finset ℕ) : price d A ≤ price (d+1) A := by
  induction d generalizing A with
  | zero => simp [price]
  | succ d ih =>
    change A.card + 2 * price d (up A) ≤ A.card + 2 * price (d+1) (up A)
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (ih (up A))) _

theorem before.overlap (h : before A B) (d : ℕ) :
    price d A + price d B + 1 ≤ price d (A ∪ B) + 2^(d+1) := by
  induction d generalizing A B with
  | zero => simp only [price]; have := h.shared; omega
  | succ d ih =>
    have top := ih h.upward
    have := h.shared
    simp only [price,up_union]
    rw [pow_succ 2 (d+1)]
    omega

theorem initial (d s : ℕ) : price d (range s) + 3 ≤ 2*s + 3*2^d := by
  induction d generalizing s with
  | zero => simp only [price,card_range,pow_zero]; omega
  | succ d ih =>
    have sub : up (range s) ⊆ range ((s+7)/8) := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      rw [mem_range] at hy ⊢
      omega
    have p := price_mono sub d
    have q := ih ((s+7)/8)
    rw [price, card_range, pow_succ]
    omega

theorem tops_succ (d : ℕ) (A : Finset ℕ) : tops (d+1) A = tops d (up A) := by
  simp only [tops,up,image_image,Function.comp_def,Nat.div_div_eq_div_mul,pow_succ']

theorem high_bound (d : ℕ) (A : Finset ℕ) : 2^d * (tops d A).card ≤ price d A := by
  induction d generalizing A with
  | zero => simp [tops,price]
  | succ d ih =>
    rw [tops_succ, pow_succ', Nat.mul_assoc, price]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (ih (up A))) (Nat.le_add_left _ _)

theorem high_count (cost : price d A ≤ 5*s) (scale : s < 2^(d+1)) :
    (tops d A).card < 10 := by
  by_contra! h
  have := high_bound d A
  have z := Nat.mul_le_mul_left (2^d) h
  rw [pow_succ] at scale
  omega

theorem branch_card (A : Finset ℕ) : (branch A).card = 8*A.card := by
  unfold branch
  rw [card_biUnion]
  · simp [Nat.mul_comm]
  · intro x _ y _ neq
    refine disjoint_left.mpr ?_
    intro i hi hj
    rw [mem_Ico] at hi hj
    omega

theorem branch_up (A : Finset ℕ) : up (branch A) ⊆ A := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨z,hz,mem⟩ := mem_biUnion.mp hy
  rw [mem_Ico] at mem
  rwa [show y / 8 = z by omega]

theorem peel (U : Finset ℕ) (n : ℕ) (fits : n ≤ U.card) :
    ∃ A B : Finset ℕ, A ∪ B = U ∧ A.card = n ∧ n + B.card = U.card ∧
      Disjoint A B ∧ before A B := by
  induction n generalizing U with
  | zero => exact ⟨∅,U,by simp [before]⟩
  | succ n ih =>
    have h : U.Nonempty := card_pos.mp (by omega)
    let x := U.min' h
    have hx : x ∈ U := min'_mem _ _
    have size := card_erase_of_mem hx
    obtain ⟨A,B,eq,ca,cb,dis,ord⟩ := ih (U.erase x) (by omega)
    have left : A ⊆ U.erase x := eq ▸ subset_union_left
    have right : B ⊆ U.erase x := eq ▸ subset_union_right
    have na : x ∉ A := fun ha => not_mem_erase x U (left ha)
    refine ⟨insert x A,B,?_,?_,by omega,?_,?_⟩
    · rw [insert_union,eq,insert_erase hx]
    · rw [card_insert_of_not_mem na,ca]
    · rw [disjoint_insert_left]
      exact ⟨fun hb => not_mem_erase x U (right hb), dis⟩
    · intro z hz y hy
      rcases mem_insert.mp hz with rfl | ha
      · exact U.min'_le _ (mem_erase.mp (right hy)).2
      · exact ord z ha y hy

structure Four (U A B C E : Finset ℕ) (t : ℕ) : Prop where
  sizeA : A.card = t
  sizeB : B.card = t
  sizeC : C.card = t
  sizeE : E.card = t
  ab : before A B
  abc : before (A ∪ B) C
  abce : before (A ∪ B ∪ C) E
  sub : A ∪ B ∪ C ∪ E ⊆ U

theorem split (U : Finset ℕ) (enough : 4*t ≤ U.card) :
    ∃ A B C E : Finset ℕ, Four U A B C E t := by
  obtain ⟨A,X,eA,ca,cx,_,a⟩ := peel U t (by omega)
  obtain ⟨B,Y,eB,cb,cy,_,b⟩ := peel X t (by omega)
  obtain ⟨C,Z,eC,cc,cz,_,c⟩ := peel Y t (by omega)
  obtain ⟨E,V,eE,ce,_,_,_⟩ := peel Z t (by omega)
  have bX : B ⊆ X := eB ▸ subset_union_left
  have yX : Y ⊆ X := eB ▸ subset_union_right
  have cY : C ⊆ Y := eC ▸ subset_union_left
  have zY : Z ⊆ Y := eC ▸ subset_union_right
  have eZ : E ⊆ Z := eE ▸ subset_union_left
  have ab := (a.restrict yX).join b
  refine ⟨A,B,C,E,ca,cb,cc,ce,a.restrict bX,ab.restrict cY,
    ((ab.restrict zY).join c).restrict eZ,?_⟩
  rw [← eA,← eB,← eC,← eE]
  simp only [union_assoc]
  exact union_subset_union (Subset.refl _) (union_subset_union (Subset.refl _)
    (union_subset_union (Subset.refl _) subset_union_left))

theorem branch_price (A : Finset ℕ) (d : ℕ) :
    price (d+1) (branch A) ≤ 8*A.card + 2*price d A := by
  rw [price,branch_card]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (price_mono (branch_up A) d)) _

theorem Four.total (g : Four U A B C E t)
    (budget : price (d+1) U ≤ 5*(8*t)) (scale : 2^(d+1) ≤ 8*t) :
    price (d+1) (branch A) + price (d+1) (branch B) +
    price (d+1) (branch C) + price (d+1) (branch E) ≤ 20*(8*t) := by
  have ha := g.ab.overlap d
  have hb := g.abc.overlap d
  have hc := g.abce.overlap d
  have bound := (price_mono g.sub d).trans (price_step d U)
  have pa := branch_price A d
  have pb := branch_price B d
  have pc := branch_price C d
  have pe := branch_price E d
  rw [g.sizeA] at pa
  rw [g.sizeB] at pb
  rw [g.sizeC] at pc
  rw [g.sizeE] at pe
  omega

theorem Four.best (g : Four U A B C E t)
    (budget : price (d+1) U ≤ 5*(8*t)) (scale : 2^(d+1) ≤ 8*t) :
    min (min (price (d+1) (branch A)) (price (d+1) (branch B)))
        (min (price (d+1) (branch C)) (price (d+1) (branch E))) ≤ 5*(8*t) := by
  have := g.total budget scale
  omega

/-! E is the set available at the beginning of the epoch. We choose
the next index before quantifying over arrivals in the current epoch. -/

def seen (n : ℕ) (w : Finset ℕ) := tops n w

structure Ready (d t n m : ℕ) (w A E : Finset ℕ) : Prop where
  width : A.card = 8*t
  budget : price d A ≤ 5*(8*t)
  sub : E ⊆ A
  enough : 7*t ≤ E.card
  clean : Disjoint E (seen n w)
  fit : ∀ x ∈ A, (x+1)*8^n ≤ m

variable {m n : ℕ} {w v : Finset ℕ}

theorem start (small : 2^d ≤ 8*t) (n : ℕ) :
    Ready d t n (8*t*8^n) ∅ (range (8*t)) (range (8*t)) := by
  have := initial d (8*t)
  refine ⟨card_range _,by omega,Subset.refl _,?_,?_,?_⟩
  · rw [card_range]; omega
  · simp [seen,tops]
  · intro x hx
    exact Nat.mul_le_mul_right _ (mem_range.mp hx)

theorem charge (v : Finset ℕ) (n : ℕ) (k : v.card ≤ t) (U : Finset ℕ) :
    U.card ≤ (U \ seen n v).card + t := by
  have hit : (seen n v).card ≤ t := card_image_le.trans k
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hit _)

theorem usable (sub : U ⊆ E) (clean : Disjoint E (seen n w)) :
    Disjoint (U \ seen n v) (seen n (w ∪ v)) := by
  refine disjoint_left.mpr ?_
  intro x hx hx'
  obtain ⟨a,b⟩ := mem_sdiff.mp hx
  unfold seen tops at hx'
  rw [image_union] at hx'
  rcases mem_union.mp hx' with old|recent
  · exact disjoint_left.mp clean (sub a) old
  · exact b recent

def leaves (n : ℕ) (V : Finset ℕ) := V.image fun x => x*8^n

theorem Ready.supply (r : Ready d t n m w A E) (few : v.card ≤ t) :
    let R := leaves n (E \ seen n v)
    6*t ≤ R.card ∧ R ⊆ range m ∧ Disjoint R (w ∪ v) := by
  have safe := usable (v := v) (Subset.refl E) r.clean
  have pos : 0 < (8:ℕ)^n := Nat.pow_pos (by decide)
  dsimp only [leaves]
  refine ⟨?_,?_,disjoint_left.mpr ?_⟩
  · rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right pos h)]
    have h := charge v n few E
    have := r.enough
    omega
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    have fit := r.fit z (r.sub (mem_sdiff.mp hz).1)
    rw [Nat.add_mul, Nat.one_mul] at fit
    rw [mem_range]
    omega
  · intro x hx mem
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact disjoint_left.mp safe hz (mem_image.mpr ⟨z*8^n, mem, Nat.mul_div_cancel z pos⟩)

theorem Ready.refine (r : Ready d t (n+1) m w A E) {P : Finset ℕ}
    (good : P ⊆ E) (size : P.card = t) (low : price d (branch P) ≤ 5*(8*t))
    (few : v.card ≤ t) :
    Ready d t n m (w ∪ v) (branch P) (branch P \ seen n v) := by
  have count : (branch P).card = 8*t := by rw [branch_card,size]
  have clean : Disjoint (branch P) (seen n w) := by
    refine disjoint_left.mpr ?_
    intro z hz hit
    have old := good (branch_up P (mem_image.mpr ⟨z,hz,rfl⟩))
    apply disjoint_left.mp r.clean old
    unfold seen
    rw [tops_succ]
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hit
    exact mem_image.mpr ⟨x/8, mem_image.mpr ⟨x,hx,rfl⟩, by
      simp only [Nat.div_div_eq_div_mul,Nat.mul_comm]⟩
  refine ⟨count,low,sdiff_subset,?_,usable (Subset.refl _) clean,?_⟩
  · have := charge v n few (branch P)
    omega
  · intro x hx
    obtain ⟨y,hy,xy⟩ := mem_biUnion.mp hx
    rw [mem_Ico] at xy
    have fit := r.fit y (r.sub (good hy))
    rw [pow_succ',← Nat.mul_assoc] at fit
    exact (Nat.mul_le_mul_right _ (show x+1 ≤ (y+1)*8 by omega)).trans fit

theorem Ready.switch (r : Ready (d+1) t (n+1) m w A E)
    (scale : 2^(d+1) ≤ 8*t) :
    ∃ P : Finset ℕ, P ⊆ E ∧ P.card = t ∧
      ∀ v : Finset ℕ, v.card ≤ t →
        Ready (d+1) t n m (w ∪ v) (branch P) (branch P \ seen n v) := by
  have supply := r.enough
  obtain ⟨I,J,K,L,h⟩ := split E (show 4*t ≤ E.card by omega)
  have total := h.total ((price_mono r.sub _).trans r.budget) scale
  have win : price (d+1) (branch I) ≤ 5*(8*t) ∨ price (d+1) (branch J) ≤ 5*(8*t) ∨
      price (d+1) (branch K) ≤ 5*(8*t) ∨ price (d+1) (branch L) ≤ 5*(8*t) := by omega
  suffices good : ∃ P : Finset ℕ, P ⊆ E ∧ P.card = t ∧ price (d+1) (branch P) ≤ 5*(8*t) by
    obtain ⟨P,sub,size,ok⟩ := good
    exact ⟨P,sub,size,fun _ fresh => r.refine sub size ok fresh⟩
  rcases win with i|j|k|l
  · exact ⟨I,fun _ a => h.sub (mem_union_left _ (mem_union_left _ (mem_union_left _ a))),h.sizeA,i⟩
  · exact ⟨J,fun _ a => h.sub (mem_union_left _ (mem_union_left _ (mem_union_right _ a))),h.sizeB,j⟩
  · exact ⟨K,fun _ a => h.sub (mem_union_left _ (mem_union_right _ a)),h.sizeC,k⟩
  · exact ⟨L,fun _ a => h.sub (mem_union_right _ a),h.sizeE,l⟩

/-! The score can be evaluated from successive sorted keys.
The gap is the number of octal digits to drop, capped at d+1. -/

def gap : ℕ → ℕ → ℕ → ℕ
  | 0, x, y => if x = y then 0 else 1
  | d+1, x, y => if x = y then 0 else gap d (x/8) (y/8) + 1

theorem add_first (d x y : ℕ) (h : x ≤ y) (mem : y ∈ A)
    (small : ∀ z ∈ A, y ≤ z) :
    price d (insert x A) + 1 = price d A + 2^gap d x y := by
  induction d generalizing A x y with
  | zero =>
    by_cases e : x = y
    · subst x; simp [gap,price,mem]
    · have out : x ∉ A := fun m => e (Nat.le_antisymm h (small _ m))
      simp [gap,price,e,card_insert_of_not_mem out,Nat.add_assoc]
  | succ d ih =>
    by_cases e : x = y
    · subst x; simp [gap,mem]
    have out : x ∉ A := fun m => e (Nat.le_antisymm h (small _ m))
    have recu := ih (A := up A) (x/8) (y/8) (Nat.div_le_div_right h)
      (mem_image.mpr ⟨y,mem,rfl⟩) (by
        intro z hz
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
        exact Nat.div_le_div_right (small _ hu))
    have lift : up (insert x A) = insert (x/8) (up A) := image_insert _ _ _
    simp only [price,lift,card_insert_of_not_mem out,gap,if_neg e,pow_succ]
    omega

def charges (d : ℕ) (f : ℕ → ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | x, y::ys => f (gap d x y) + charges d f y ys

theorem single_price (d x : ℕ) : price d {x} + 1 = 2^(d+1) := by
  induction d generalizing x with
  | zero => simp [price]
  | succ d ih =>
    have z := ih (x/8)
    rw [price,card_singleton,show up {x} = {x/8} by simp [up],pow_succ 2 (d+1)]
    omega

theorem evaluate (d x : ℕ) (xs : List ℕ) (sorted : (x::xs).Pairwise (· ≤ ·)) :
    price d (x::xs).toFinset + 1 =
      2^(d+1) + charges d (fun j => 2^j-1) x xs := by
  induction xs generalizing x with
  | nil => simpa [charges] using single_price d x
  | cons y ys ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp sorted
    have first := add_first (A := (y::ys).toFinset) d x y (a y (by simp)) (by simp) (by
      intro z hz
      simp only [List.mem_toFinset,List.mem_cons] at hz
      rcases hz with rfl|inys
      · exact Nat.le_refl _
      · exact (List.pairwise_cons.mp b).1 z inys)
    have tail := ih y b
    rw [List.toFinset_cons,charges]
    have pos : 0 < (2:ℕ)^gap d x y := Nat.pow_pos (by decide)
    omega

theorem gap_pay (d x : ℕ) (xs : List ℕ) :
    charges d id x xs ≤ charges d (fun j => 2^j-1) x xs := by
  induction xs generalizing x with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    rw [charges,charges]
    have grow : ∀ n : ℕ, n < 2^n := by
      intro n
      induction n with
      | zero => decide
      | succ n prev => rw [pow_succ]; omega
    exact Nat.add_le_add (Nat.le_sub_one_of_lt (grow (gap d x y))) (ih y)

theorem edit_bound (d x : ℕ) (xs : List ℕ) (sorted : (x::xs).Pairwise (· ≤ ·))
    (low : price d (x::xs).toFinset ≤ 5*s) : charges d id x xs ≤ 5*s := by
  have eq := evaluate d x xs sorted
  have pay := gap_pay d x xs
  have pos : 0 < (2:ℕ)^(d+1) := Nat.pow_pos (by decide)
  omega

/-! The pages used in the static rank and retrieval index. The code
writes the low octal digits first, in base 16. The top bit of the last
nibble terminates an edit. A zero-filled tail contains no terminator. -/
namespace Page

variable {x y z p e q s f u : ℕ}

theorem gap_pos (neq : x ≠ y) (p : ℕ) : 0 < gap p x y := by
  cases p <;> simp [gap,neq]

theorem common (fit : gap p x y ≤ p) : x / 8^gap p x y = y / 8^gap p x y := by
  induction p generalizing x y with
  | zero =>
    by_cases eq : x = y
    · rw [eq]
    · simp [gap,eq] at fit
  | succ p ih =>
    by_cases eq : x = y
    · rw [eq]
    simp only [gap,if_neg eq] at fit ⊢
    have ans := ih (Nat.le_of_succ_le_succ fit)
    simpa only [pow_succ',Nat.div_div_eq_div_mul] using ans

theorem widen (h : x / 8^q = y / 8^q) (small : q ≤ e) : x / 8^e = y / 8^e := by
  rw [← Nat.add_sub_of_le small, pow_add, ← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul, h]

theorem low (h : x / 8^q = y / 8^q) (small : q ≤ e) :
    x % 8^e / 8^q = y % 8^e / 8^q := by
  rw [← Nat.add_sub_of_le small, pow_add, Nat.mod_mul_right_div_self,
    Nat.mod_mul_right_div_self, h]

def put : ℕ → ℕ → ℕ → ℕ
  | 0, _, c => c
  | n+1, v, c => v%8 + (if n = 0 then 8 else 0) + 16*put n (v/8) c

theorem put_eq (v c q : ℕ) : put q (v % 8^q) c = put q v c := by
  induction q generalizing v with
  | zero => rfl
  | succ q ih =>
    rw [pow_succ', put, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ih, put]

theorem put_fit (v c a : ℕ) (bound : c < 16^a) (q : ℕ) : put q v c < 16^(q+a) := by
  induction q generalizing v with
  | zero => simpa [put]
  | succ q ih =>
    have tail := ih (v/8)
    rw [Nat.succ_add,pow_succ,put]
    split <;> omega

def scan : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _ => none
  | n+1, x, c =>
    if 8 ≤ c%16 then some (8*(x/8) + c%8,c/16)
    else (scan n (x/8) (c/16)).map fun (v,z) => (8*v + c%8,z)

theorem zero_tail (n x : ℕ) : scan n x 0 = none := by
  induction n generalizing x <;> simp_all [scan]

theorem scan_put (pos : 0 < q) (room : q ≤ f) (same : x / 8^q = y / 8^q) (c : ℕ) :
    scan f x (put q y c) = some (y,c) := by
  induction q generalizing f x y with
  | zero => omega
  | succ q ih =>
    cases f with
    | zero => omega
    | succ f =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at same
      rw [put,scan]
      by_cases h : q = 0
      · subst q
        simp only [pow_zero,Nat.div_one] at same
        simp only [if_true,put]
        rw [if_pos (by omega)]
        congr 2 <;> omega
      · rw [if_neg h, if_neg (by omega)]
        rw [show (y%8+0+16*put q (y/8) c)/16 = put q (y/8) c by omega]
        rw [ih (by omega) (by omega) same]
        simp only [Option.map]
        congr 2
        omega

def pack (p e : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | x, y::ys => put (gap p x y) (y % 8^e) (pack p e y ys)

def read (e : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n+1, x, c =>
    match scan e x c with
    | none => []
    | some (y,z) => y :: read e n y z

def narrow (p e : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | x, y::ys => gap p x y ≤ e ∧ narrow p e y ys

theorem fits (p e x : ℕ) (xs : List ℕ) : pack p e x xs < 16^charges p id x xs := by
  induction xs generalizing x with
  | nil => simp [pack,charges]
  | cons y ys ih => exact put_fit _ _ _ (ih y) _

theorem count {xs : List ℕ} (ord : (x::xs).Pairwise (· < ·)) (p : ℕ) :
    xs.length ≤ charges p id x xs := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨less,rest⟩ := List.pairwise_cons.mp ord
    have := gap_pos (less y (by simp)).ne p
    have := ih rest
    simp only [List.length_cons,charges,id]
    omega

theorem decode {xs : List ℕ} (ord : (x::xs).Pairwise (· < ·))
    (width : e ≤ p) (ok : narrow p e x xs) (fuel : xs.length ≤ f) :
    read e f (x % 8^e) (pack p e x xs) = xs.map (· % 8^e) := by
  induction xs generalizing x f with
  | nil => cases f <;> simp [pack,read,zero_tail]
  | cons y ys ih =>
    obtain ⟨less,rest⟩ := List.pairwise_cons.mp ord
    have ne := (less y (by simp)).ne
    obtain ⟨le,tail⟩ := ok
    cases f with
    | zero => simp at fuel
    | succ f =>
      have same := low (common (le.trans width)) le
      rw [pack,read,scan_put (gap_pos ne _) le same]
      simpa only [List.map_cons] using congrArg (List.cons (y%8^e))
        (ih rest tail (Nat.le_of_succ_le_succ fuel))

/-- The current first key is separate. The first output list holds
the other keys of its page. The remaining pages have their own headers. -/
abbrev Pages := List (ℕ × List ℕ)

def layout (p e : ℕ) : ℕ → ℕ → List ℕ → List ℕ × Pages
  | _, _, [] => ([],[])
  | u, x, y::ys =>
    let k := gap p x y
    if k ≤ e ∧ u+k ≤ 4*e then
      let ans := layout p e (u+k) y ys
      (y::ans.1,ans.2)
    else
      let ans := layout p e 0 y ys
      ([], (y,ans.1)::ans.2)

def flatten : Pages → List ℕ
  | [] => []
  | (x,w)::R => x :: (w ++ flatten R)

def good (p e : ℕ) (a : ℕ × List ℕ) :=
  narrow p e a.1 a.2 ∧ charges p id a.1 a.2 ≤ 4*e

structure Spec (p e u x : ℕ) (xs left : List ℕ) (R : Pages) : Prop where
  keep : left ++ flatten R = xs
  here : narrow p e x left
  room : u + charges p id x left ≤ 4*e
  valid : ∀ a ∈ R, good p e a
  pay : e * R.length ≤ u + charges p id x xs

theorem build (room : u ≤ 4*e) (p x : ℕ) (xs : List ℕ) :
    Spec p e u x xs (layout p e u x xs).1 (layout p e u x xs).2 := by
  induction xs generalizing u x with
  | nil =>
    simp only [layout]
    exact ⟨rfl,trivial,room,by simp,by simp⟩
  | cons y ys ih =>
    simp only [layout]
    split
    next h =>
      have prev := ih h.2 y
      refine ⟨by simp [prev.keep],⟨h.1,prev.here⟩,?_,prev.valid,?_⟩
      · simpa only [charges,id,Nat.add_assoc] using prev.room
      · simpa only [charges,id,Nat.add_assoc] using prev.pay
    next h =>
      have prev := ih (Nat.zero_le _) y
      refine ⟨by simp [flatten,prev.keep],trivial,room,?_,?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|later
        · exact ⟨prev.here,by simpa using prev.room⟩
        · exact prev.valid _ later
      · have last := prev.pay
        simp only [List.length_cons,Nat.mul_succ,charges,id]
        omega

def pages (p e x : ℕ) (xs : List ℕ) : Pages :=
  let ans := layout p e 0 x xs
  (x,ans.1)::ans.2

theorem directory {xs : List ℕ} (ord : (x::xs).Pairwise (· < ·))
    (lowCost : price p (x::xs).toFinset ≤ 5*s) (e : ℕ) :
    flatten (pages p e x xs) = x::xs ∧ (∀ a ∈ pages p e x xs, good p e a) ∧
      e * (pages p e x xs).length ≤ 5*s + e := by
  have a := build (e := e) (Nat.zero_le _) p x xs
  have fee := edit_bound p x xs (ord.imp (fun h => Nat.le_of_lt h)) lowCost
  simp only [pages]
  refine ⟨by rw [flatten,a.keep],?_,?_⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl|later
    · exact ⟨a.here,by simpa using a.room⟩
    · exact a.valid _ later
  · rw [List.length_cons,Nat.mul_succ]
    have := a.pay
    omega

/-- Input to the microtable consists of the low e digits of the
first key, the body and one more field for the query. -/
def raw (e x c : ℕ) : List ℕ := x%8^e :: read e (4*e) (x%8^e) c

def restored (e x c : ℕ) := (raw e x c).map (fun v => 8^e * (x / 8^e) + v)

theorem equal_top {xs : List ℕ} (width : e ≤ p) (ok : narrow p e x xs) :
    ∀ y ∈ x::xs, x/8^e = y/8^e := by
  induction xs generalizing x with
  | nil => simp
  | cons a as ih =>
    obtain ⟨small,ok⟩ := ok
    have eq := widen (common (small.trans width)) small
    intro y hy
    rcases List.mem_cons.mp hy with rfl|mem
    · rfl
    · exact eq.trans (ih ok y mem)

theorem raw_ok {xs : List ℕ} (ord : (x::xs).Pairwise (· < ·))
    (width : e ≤ p) (ok : good p e (x,xs)) :
    raw e x (pack p e x xs) = (x::xs).map (· % 8^e) := by
  unfold raw
  rw [decode ord width ok.1 ((count ord p).trans ok.2)]
  rfl

theorem restore {xs : List ℕ} (ord : (x::xs).Pairwise (· < ·))
    (width : e ≤ p) (ok : good p e (x,xs)) :
    restored e x (pack p e x xs) = x::xs := by
  rw [restored, raw_ok ord width ok, List.map_map]
  apply Eq.trans _ (List.map_id (x::xs))
  apply List.map_congr_left
  intro v hv
  simp only [Function.comp_apply,id]
  rw [equal_top width ok.1 v hv]
  exact Nat.div_add_mod _ _

def find (y : ℕ) (xs : List ℕ) : Option ℕ :=
  if y ∈ xs then some (xs.indexOf y) else none

theorem shift_find (n y : ℕ) (ys : List ℕ) :
    find (n+y) (ys.map (n+·)) = find y ys := by
  have mem : n+y ∈ ys.map (n+·) ↔ y ∈ ys := by simp
  have idx : (ys.map (n+·)).indexOf (n+y) = ys.indexOf y := by
    clear mem
    induction ys with
    | nil => rfl
    | cons v vs ih =>
      by_cases eq : v = y
      · simp [List.indexOf_cons,eq]
      · have neq : n+v ≠ n+y := by omega
        simp [List.indexOf_cons,(beq_eq_false_iff_ne _ _).mpr neq,(beq_eq_false_iff_ne _ _).mpr eq,ih]
  simp only [find,mem,idx]

def byKey (e x c y : ℕ) :=
  if x/8^e = y/8^e then find (y%8^e) (raw e x c) else none

theorem local_rank {xs : List ℕ} (ord : (x::xs).Pairwise (· < ·))
    (width : e ≤ p) (ok : good p e (x,xs)) (y : ℕ) :
    byKey e x (pack p e x xs) y = find y (x::xs) := by
  rw [byKey]
  split
  next h =>
    have ans := shift_find (8^e * (x / 8^e)) (y % 8^e) (raw e x (pack p e x xs))
    rw [show 8^e*(x/8^e)+y%8^e = y by rw [h,Nat.div_add_mod],
      show (raw e x (pack p e x xs)).map (8^e*(x/8^e)+·) = x::xs from
        restore ord width ok] at ans
    exact ans.symm
  next h =>
    have miss : y ∉ x::xs := fun hy => h (equal_top width ok.1 y hy)
    simp [find,miss]

def byOrdinal (e x c j : ℕ) : Option ℕ :=
  (raw e x c)[j]?.map (8^e*(x/8^e)+·)

theorem local_select {xs : List ℕ} (ord : (x::xs).Pairwise (· < ·))
    (width : e ≤ p) (ok : good p e (x,xs)) (j : ℕ) :
    byOrdinal e x (pack p e x xs) j = (x::xs)[j]? := by
  rw [byOrdinal, ← List.getElem?_map]
  exact congrArg (fun l : List ℕ => l[j]?) (restore ord width ok)

theorem body_bound {xs : List ℕ} (ord : (x::xs).Pairwise (· < ·))
    (ok : good p e (x,xs)) :
    pack p e x xs < 2^(16*e) ∧ (x::xs).length ≤ 8^e := by
  have b : charges p id x xs ≤ 4*e := ok.2
  refine ⟨?_,?_⟩
  · have g := (fits p e x xs).trans_le (Nat.pow_le_pow_right (by decide) b)
    rwa [show 16*e = 4*(4*e) by omega, pow_mul]
  · have len := (count ord p).trans b
    have grow : ∀ j : ℕ, 4*j+1 ≤ 8^j := by
      intro j
      induction j with
      | zero => decide
      | succ j ih => rw [pow_succ]; omega
    rw [List.length_cons]
    exact (Nat.succ_le_succ len).trans (grow e)

/-! Header routing specified by the rightmost page start at most the
request. The recursion expresses the specification, not the word cost. -/

def ahead (y : ℕ) : Pages → Bool
  | [] => false
  | (z,_)::_ => decide (z ≤ y)

def probe (p e y : ℕ) : Pages → Option ℕ
  | [] => none
  | (x,xs)::R =>
    if ahead y R then (probe p e y R).map (fun i => (x::xs).length+i)
    else byKey e x (pack p e x xs) y

def takeKey (p e : ℕ) : ℕ → Pages → Option ℕ
  | _, [] => none
  | j, (x,xs)::R =>
    if j < (x::xs).length then byOrdinal e x (pack p e x xs) j
    else takeKey p e (j-(x::xs).length) R

-- Work directly with Nat's boolean equality, also used by the executable.
theorem index_append (y : ℕ) (a b : List ℕ) :
    (a ++ b).indexOf y =
      if y ∈ a then a.indexOf y else a.length + b.indexOf y := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    by_cases m : x = y
    · simp [m,List.indexOf_cons]
    · simp only [List.cons_append,List.indexOf_cons,(beq_eq_false_iff_ne _ _).mpr m,
        Bool.false_eq_true,cond_false,List.mem_cons,Ne.symm m,false_or,ih,List.length_cons]
      split <;> omega

theorem key_lookup (width : e ≤ p) {R : Pages} (ord : (flatten R).Pairwise (· < ·))
    (ok : ∀ a ∈ R, good p e a) (y : ℕ) :
    probe p e y R = find y (flatten R) := by
  induction R with
  | nil => simp [probe,flatten,find]
  | cons a R ih =>
    rcases a with ⟨x,xs⟩
    have ord' : ((x::xs) ++ flatten R).Pairwise (· < ·) := ord
    obtain ⟨left,right,sep⟩ := List.pairwise_append.mp ord'
    rw [probe,show flatten ((x,xs)::R) = (x::xs) ++ flatten R by rfl]
    split
    next h =>
      have small : ∃ z ∈ flatten R, z ≤ y := by
        cases R with
        | nil => simp [ahead] at h
        | cons b B =>
          exact ⟨b.1,by simp [flatten],by simpa [ahead] using h⟩
      obtain ⟨z,hz,le⟩ := small
      have miss : y ∉ x::xs := fun m => Nat.not_le_of_lt (sep _ m z hz) le
      rw [ih right (fun a ha => ok a (List.mem_cons_of_mem _ ha))]
      simp only [find,List.mem_append,miss,false_or,index_append,if_false]
      split <;> rfl
    next h =>
      have miss : y ∉ flatten R := by
        cases R with
        | nil => simp [flatten]
        | cons b B =>
          rcases b with ⟨z,zs⟩
          have sm : y < z := by simpa [ahead] using h
          have sep' : ∀ v ∈ zs ++ flatten B, z < v := (List.pairwise_cons.mp right).1
          intro mem
          rcases List.mem_cons.mp mem with eq|tail
          · omega
          · have := sep' y tail
            omega
      rw [local_rank left width (ok _ (by simp))]
      simp only [find,List.mem_append,miss,or_false]
      split
      · next hy => rw [index_append,if_pos hy]
      · rfl

theorem ordinal_lookup (width : e ≤ p) {R : Pages} (ord : (flatten R).Pairwise (· < ·))
    (ok : ∀ a ∈ R, good p e a) (j : ℕ) :
    takeKey p e j R = (flatten R)[j]? := by
  induction R generalizing j with
  | nil => simp [takeKey,flatten]
  | cons a R ih =>
    rcases a with ⟨x,xs⟩
    have ord' : ((x::xs) ++ flatten R).Pairwise (· < ·) := ord
    obtain ⟨left,right,_⟩ := List.pairwise_append.mp ord'
    rw [takeKey, show flatten ((x,xs)::R) = (x::xs) ++ flatten R by rfl]
    split
    next h =>
      rw [List.getElem?_append_left h]
      exact local_select left width (ok _ (by simp)) _
    next h =>
      rw [List.getElem?_append_right (Nat.le_of_not_lt h)]
      exact ih right (fun a ha => ok a (List.mem_cons_of_mem _ ha)) _

theorem index {xs : List ℕ} (ord : (x::xs).Pairwise (· < ·))
    (lowCost : price p (x::xs).toFinset ≤ 5*s) (width : e ≤ p) :
    let R := pages p e x xs
    e * R.length ≤ 5*s+e ∧
    (∀ y, probe p e y R = find y (x::xs)) ∧
    (∀ j, takeKey p e j R = (x::xs)[j]?) := by
  obtain ⟨same,ok,pay⟩ := directory ord lowCost e
  have o : (flatten (pages p e x xs)).Pairwise (· < ·) := by rwa [same]
  refine ⟨pay,fun y => ?_,fun j => ?_⟩
  · simpa only [same] using key_lookup width o ok y
  · simpa only [same] using ordinal_lookup width o ok j

/-- The bit count is for the arrays of two headers and one body per
page. The at most nine full high parts and working registers are extra. -/
theorem array_bits {xs : List ℕ} (ord : (x::xs).Pairwise (· < ·))
    (lowCost : price p (x::xs).toFinset ≤ 5*s) (cap : p ≤ s) (pos : 0 < p) :
    let pageSize := max 1 (p / 128)
    let f := 4*p+8
    (pages p pageSize x xs).length * (2*f+16*pageSize) ≤ 12480*s := by
  let pageSize := max 1 (p/128)
  have small : pageSize ≤ s := by dsimp [pageSize]; omega
  have width : 2*(4*p+8)+16*pageSize ≤ 2080*pageSize := by dsimp [pageSize]; omega
  have pay := (directory ord lowCost pageSize).2.2
  have bd := Nat.mul_le_mul_left (pages p pageSize x xs).length width
  rw [Nat.mul_left_comm, Nat.mul_comm (pages p pageSize x xs).length pageSize] at bd
  exact bd.trans (by omega)

theorem scale {s p : ℕ} (size : 2^p ≤ s) : p ≤ s := by
  have : p < 2^p := by
    induction p with
    | zero => decide
    | succ p ih => rw [pow_succ]; omega
  omega

theorem header (scale : s < 2^(p+1)) (r : ℕ) (small : r < 10) (x : ℕ) :
    r * 8^p + x % 8^p < 2^(4*p+7) ∧ 6*s < 2^(4*p+7) := by
  have key : r*8^p+x%8^p < 10*8^p := by
    have lo := Nat.mod_lt x (show 0 < (8:ℕ)^p from Nat.pow_pos (by decide))
    have hi := Nat.mul_le_mul_right (8^p) (show r ≤ 9 by omega)
    omega
  have a := Nat.pow_le_pow_right (n := 2) (by decide) (show 3*p ≤ 4*p by omega)
  have b := Nat.pow_le_pow_right (n := 2) (by decide) (show p ≤ 4*p by omega)
  rw [show 8^p = (2:ℕ)^(3*p) by rw [pow_mul]; rfl] at key ⊢
  rw [pow_add, show (2:ℕ)^7 = 128 by decide]
  rw [pow_succ] at scale
  omega

theorem within {R : Pages} (ord : (flatten R).Pairwise (· < ·)) (a : ℕ × List ℕ)
    (ha : a ∈ R) : (a.1::a.2).Pairwise (· < ·) := by
  induction R with
  | nil => simp at ha
  | cons b R ih =>
    have both : ((b.1::b.2) ++ flatten R).Pairwise (· < ·) := ord
    obtain ⟨here,rest,_⟩ := List.pairwise_append.mp both
    rcases List.mem_cons.mp ha with rfl|later
    · exact here
    · exact ih rest later

theorem slots (R : Pages) : R.length ≤ (flatten R).length := by
  induction R with
  | nil => simp
  | cons b R ih =>
    simp only [flatten,List.length_cons,List.length_append]
    omega

/-- All parameters of the page codec are chosen from the number of keys.
The guard-bit computation for a packed search is a separate step. -/
theorem checked {xs : List ℕ} (ord : (x::xs).Pairwise (· < ·))
    (size : (x::xs).length = s) (two : 2 ≤ s)
    (cost : price s.log2 (x::xs).toFinset ≤ 5*s) :
    let p := s.log2
    let e := max 1 (p/128)
    let R := pages p e x xs
    (tops p (x::xs).toFinset).card < 10 ∧
    R.length ≤ s ∧ R.length * (2*(4*p+8)+16*e) ≤ 12480*s ∧
    (∀ a ∈ R, pack p e a.1 a.2 < 2^(16*e) ∧ (a.1::a.2).length ≤ 8^e) ∧
    (∀ y, probe p e y R = find y (x::xs)) ∧
    (∀ j, takeKey p e j R = (x::xs)[j]?) := by
  have nz : s ≠ 0 := by omega
  have high : s < 2^(s.log2+1) := (Nat.log2_lt nz).mp (by omega)
  have pos : 0 < s.log2 := by
    by_contra! h
    have bad := (Nat.log2_lt nz).mp (show s.log2 < 1 by omega)
    omega
  let e := max 1 (s.log2/128)
  have width : e ≤ s.log2 := by dsimp [e]; omega
  obtain ⟨same,ok,_⟩ := directory ord cost e
  have o : (flatten (pages s.log2 e x xs)).Pairwise (· < ·) := by rwa [same]
  have len := slots (pages s.log2 e x xs)
  rw [same,size] at len
  exact ⟨high_count cost high,len,array_bits ord cost (scale (Nat.log2_self_le nz)) pos,
    fun a ha => body_bound (within o a ha) (ok a ha), (index ord cost width).2⟩

end Page

end MissingItems.Wide

namespace MissingItems.Wide
/-! Horizontal sums. For f = d+1, each field has d payload bits and
one guard. Twice the masked guard weighs 2^f, hence one modulo 2^f-1. -/
namespace Packed

def radix (d : ℕ) := 2^(d+1)
def ones (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | q+1 => radix d * ones d q + 1

def encode (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => radix d * encode d xs + x

def repeatWord (d q : ℕ) := (2^((d+1)*q)-1) / (radix d - 1)

def sumGuards (d q z : ℕ) :=
  (2 * (z &&& (2^d * repeatWord d q))) % (radix d - 1)

def rank (d q packed y : ℕ) :=
  sumGuards d q ((2^d + y)*repeatWord d q - packed)

def firstLane (d q z : ℕ) :=
  sumGuards d q ((z-1) - ((z-1) &&& z))

variable {d q u v x y z : ℕ}

theorem double (d : ℕ) : radix d = 2^d*2 := by rw [radix,pow_succ]

theorem pos (d : ℕ) : 0 < 2^d := Nat.pow_pos (by decide)
theorem below (d : ℕ) : 2^d < radix d := by have := pos d; rw [double]; omega

theorem repeat_div (d q : ℕ) : repeatWord d q = ones d q := by
  rw [repeatWord,pow_mul,← radix]
  have plus : ∀ n, ones d n * (radix d - 1) + 1 = radix d ^ n := by
    intro n
    induction n with
    | zero => simp [ones]
    | succ n ih =>
      rw [ones,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.add_assoc,
          Nat.sub_add_cancel (show 1 ≤ radix d from Nat.le_trans (pos d) (below d).le),
          ← Nat.mul_succ,Nat.succ_eq_add_one,ih,pow_succ']
  exact (Nat.div_eq_of_eq_mul_left (by have := below d; have := pos d; omega)
    (by rw [← plus]; omega))

theorem and_split (a b : ℕ) (hu : u < 2^d) (hv : v < 2^d) :
    (2^d * a + u) &&& (2^d * b + v) = 2^d*(a &&& b) + (u &&& v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_mul_pow_two_add _ hu,Nat.testBit_mul_pow_two_add _ hv,
      Nat.testBit_mul_pow_two_add _ (Nat.lt_of_le_of_lt Nat.and_le_left hu)]
  split <;> simp [Nat.testBit_and]

theorem high_bit (ha : x < radix d) :
    x.testBit d = decide (2^d ≤ x) := by
  by_cases h : 2^d ≤ x
  · have lo : x-2^d < 2^d := by rw [double] at ha; omega
    have e : x = 2^d*1+(x-2^d) := by omega
    conv => lhs; rw [e,Nat.testBit_mul_pow_two_add _ lo]
    simp [h,Nat.testBit_zero]
  · rw [Nat.testBit_lt_two_pow (by omega)]
    simp [h]

theorem top (ha : x < radix d) :
    (x &&& 2^d) = if 2^d ≤ x then 2^d else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_two_pow]
  by_cases h : d = i
  · subst i
    rw [high_bit ha]
    split <;> simp_all [Nat.testBit_two_pow]
  · split <;> simp [h,Nat.testBit_two_pow]

theorem residue (d a b : ℕ) :
    (radix d * a + b) % (radix d-1) = (a+b) % (radix d-1) := by
  have eq : radix d * a + b = (radix d-1)*a + (a+b) := by
    rw [← Nat.add_assoc,← Nat.succ_mul,Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ radix d from Nat.le_trans (pos d) (below d).le)]
  rw [eq,Nat.mul_add_mod]

theorem step (z : ℕ) (ha : x < radix d) (q : ℕ) :
    sumGuards d (q+1) (radix d * z + x) =
    (sumGuards d q z + if 2^d ≤ x then 1 else 0) % (radix d-1) := by
  have e : 2^d * ones d (q+1) = radix d * (2^d * ones d q) + 2^d := by
    rw [ones,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm]
  simp only [sumGuards, repeat_div]
  rw [e]
  erw [and_split _ _ ha (below d)]
  rw [top ha,Nat.mul_add,Nat.mul_left_comm 2]
  erw [residue d, Nat.mod_add_mod]
  split
  · rw [show (2:ℕ)*2^d = radix d by rw [double,Nat.mul_comm]]
    simpa only [Nat.mul_one,Nat.add_comm] using (residue d 1 (2*(z &&& 2^d * ones d q)))
  · simp

@[simp] theorem empty (d q : ℕ) : sumGuards d q 0 = 0 := by simp [sumGuards]

theorem repeated_fits {a : ℕ} (ha : a < radix d) (q : ℕ) :
    a * ones d q < radix d ^ q := by
  induction q with
  | zero => simp [ones]
  | succ q ih =>
    rw [ones,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm,pow_succ']
    have := Nat.mul_le_mul_left (radix d) (show a*ones d q+1 ≤ radix d^q from ih)
    rw [Nat.mul_add,Nat.mul_one] at this
    omega

theorem fits {a : ℕ} {xs : List ℕ} (small : ∀ x ∈ xs, x ≤ a) :
    encode d xs ≤ a * ones d xs.length := by
  induction xs with
  | nil => simp [encode,ones]
  | cons x xs ih =>
    rw [encode,List.length_cons,ones,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm a]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih (fun u hu => small u (by simp [hu]))))
      (small _ (by simp))

theorem rank_correct {xs : List ℕ} (small : ∀ x ∈ xs, x < 2^d)
    (width : xs.length < 2^d) (target : y < 2^d) :
    rank d xs.length (encode d xs) y = xs.countP (fun x => decide (x ≤ y)) := by
  induction xs with
  | nil => simp [rank,encode,repeat_div,ones]
  | cons x xs ih =>
    have sm : x < 2^d := small x (by simp)
    have tail : ∀ z ∈ xs, z < 2^d := fun z hz => small z (by simp [hz])
    rw [List.length_cons] at width
    have bound : encode d xs ≤ (2^d+y) * ones d xs.length :=
      fits (fun z hz => by have := tail z hz; omega)
    have lo : 2^d + y - x < radix d := by rw [double]; omega
    have split :
        (2^d+y) * ones d (xs.length+1) - encode d (x::xs) =
        radix d * ((2^d+y) * ones d xs.length - encode d xs) + (2^d+y-x) := by
      rw [ones,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2^d+y),
        encode,Nat.mul_sub_left_distrib]
      have := Nat.mul_le_mul_left (radix d) bound
      omega
    have ih' := ih tail (by omega)
    simp only [rank,repeat_div] at ih' ⊢
    rw [List.length_cons, split,step _ lo,ih',List.countP_cons]
    simp only [decide_eq_true_eq,show (2^d ≤ 2^d+y-x) = (x ≤ y) by exact propext (by omega)]
    apply Nat.mod_eq_of_lt
    have := List.countP_le_length (fun a : ℕ => decide (a ≤ y)) (l := xs)
    rw [double]
    split <;> omega

/-- The new ones when subtracting one in the lowest occupied field
are confined below its guard, even if the guard itself was set. -/
theorem low (ha : x < radix d) : x-1-((x-1) &&& x) < 2^d := by
  have := pos d
  by_cases h : 2^d ≤ x-1
  · have ge : 2^d ≤ ((x-1) &&& x) := by
      by_contra! h'
      have t := Nat.testBit_lt_two_pow h'
      rw [Nat.testBit_and,high_bit (show x-1 < radix d by omega),high_bit ha] at t
      simp [h,show 2^d ≤ x by omega] at t
    rw [double] at ha
    omega
  · omega

theorem first_here (y : ℕ) (nz : 0 < x) (ha : x < radix d) (q : ℕ) :
    firstLane d (q+1) (radix d * y + x) = 0 := by
  have sub : radix d*y+x-1 = radix d*y+(x-1) := by omega
  have same : y &&& y = y := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp [Nat.testBit_and]
  have pe : ((radix d*y+x-1) - ((radix d*y+x-1) &&& (radix d*y+x))) =
      radix d*0 + (x-1 - ((x-1) &&& x)) := by
    rw [sub]
    erw [and_split y y (show x-1 < radix d by omega) ha]
    rw [same]
    unfold radix
    omega
  rw [firstLane,pe,step _ ((low ha).trans (below d))]
  simp [Nat.not_le_of_lt (low ha)]

theorem first_next (nz : 0 < y) (q : ℕ) :
    firstLane d (q+1) (radix d * y) =
      (firstLane d q y + 1) % (radix d - 1) := by
  have posB : 0 < radix d := Nat.lt_trans (pos d) (below d)
  have lo : radix d - 1 < radix d := by omega
  have eq : radix d*y-1 = radix d*(y-1)+(radix d-1) := by
    rw [Nat.mul_sub_left_distrib,Nat.mul_one]
    have h := Nat.mul_le_mul_left (radix d) (show 1 ≤ y from nz)
    omega
  have mg : ((radix d*y-1) &&& (radix d*y)) = radix d*((y-1) &&& y) := by
    have e := and_split (y-1) y lo posB
    simpa [eq] using e
  have pe : radix d*y-1 - ((radix d*y-1) &&& (radix d*y)) =
      radix d*(y-1-((y-1) &&& y)) + (radix d-1) := by
    rw [mg,eq,Nat.mul_sub_left_distrib (radix d) (y-1) ((y-1) &&& y)]
    have := Nat.mul_le_mul_left (radix d) (show ((y-1) &&& y) ≤ y-1 from Nat.and_le_left)
    omega
  rw [firstLane,pe,step _ lo,if_pos (show 2^d ≤ radix d-1 from Nat.le_sub_one_of_lt (below d))]
  rfl

/-- Quotient of the least set bit index by the lane width. The two
divisibility assertions say all lower lanes vanish, but this one does not. -/
theorem first_correct (width : q < 2^d) (nz : 0 < z) (small : z < radix d ^ q) :
    let i := firstLane d q z
    i < q ∧ radix d ^ i ∣ z ∧ ¬radix d ^ (i+1) ∣ z := by
  dsimp only
  induction q generalizing z with
  | zero => simp at small; omega
  | succ q ih =>
    have posB : 0 < radix d := Nat.lt_trans (pos d) (below d)
    obtain ⟨y,x,lo,rfl⟩ : ∃ y x, x < radix d ∧ z = radix d*y+x :=
      ⟨z / radix d,z % radix d,Nat.mod_lt _ posB,(Nat.div_add_mod _ _).symm⟩
    by_cases hx : x = 0
    · simp only [hx,Nat.add_zero] at nz small ⊢
      rw [pow_succ'] at small
      obtain ⟨lt,dv,nd⟩ := ih (by omega) (Nat.pos_of_mul_pos_left nz) (Nat.lt_of_mul_lt_mul_left small)
      have limit : firstLane d q y+1 < radix d-1 := by
        have := below d
        omega
      rw [first_next (Nat.pos_of_mul_pos_left nz),Nat.mod_eq_of_lt limit,
          pow_succ' _ (firstLane d q y),pow_succ' _ (firstLane d q y+1)]
      exact ⟨by omega,Nat.mul_dvd_mul_left _ dv, fun h => nd (Nat.dvd_of_mul_dvd_mul_left posB h)⟩
    · rw [first_here y (by omega) lo,pow_zero,pow_one]
      refine ⟨by omega,one_dvd _,fun h => hx ?_⟩
      have h' := Nat.mod_eq_zero_of_dvd h
      rwa [Nat.mul_add_mod,Nat.mod_eq_of_lt lo] at h'

theorem scratch (d q z : ℕ) :
    ones d q < radix d^q ∧ 2^d * ones d q < radix d^q ∧
    2 * (z &&& (2^d * ones d q)) < 2^((d+1)*q+1) := by
  have hi := repeated_fits (below d) q
  have one := repeated_fits (show 1 < radix d by have := pos d; have := below d; omega) q
  rw [Nat.one_mul] at one
  refine ⟨one,hi,?_⟩
  have le : (z &&& (2^d * ones d q)) ≤ 2^d * ones d q := Nat.and_le_right
  rw [pow_succ,pow_mul,Nat.mul_comm]
  exact Nat.mul_lt_mul_of_pos_right (le.trans_lt hi) (by decide)

theorem guarded {xs : List ℕ} (small : ∀ x ∈ xs, x < 2^d)
    (target : y < 2^d) :
    encode d xs ≤ (2^d+y)*ones d xs.length ∧
    (2^d+y)*ones d xs.length < radix d^xs.length :=
  ⟨fits (fun x hx => by have := small x hx; omega),
    repeated_fits (by rw [double]; omega) _⟩

/-- Pads an arbitrary nonempty bitmap of at most 8s bits. If d=4p+7,
the rounded width is at most 8s+4p+8 bits. -/
theorem lanes {p s n : ℕ} (scale : s < 2^(p+1)) (hp : p ≤ s)
    (two : 2 ≤ s) (lo : 0 < n) (hi : n ≤ 8*s) :
    let f := 4*p+8
    let a := (n-1)/f+1
    a ≤ s ∧ a < 2^(4*p+7) ∧ n ≤ f*a ∧ f*a ≤ 16*s := by
  let f := 4*p+8
  let a := (n-1)/f+1
  have hf : 0 < f := by dsimp [f]; omega
  have c := Nat.div_add_mod (n-1) f
  have r := Nat.mod_lt (n-1) hf
  have steps : a ≤ s := by
    change (n-1)/f+1 ≤ s
    apply (Nat.div_lt_iff_lt_mul hf).mpr
    have := Nat.mul_le_mul_left s (show 8 ≤ f by dsimp [f]; omega)
    omega
  have large : 6*s < 2^(4*p+7) := (Page.header scale 0 (by decide) 0).2
  have low : n ≤ f*a := by rw [show a = (n-1)/f+1 by rfl,Nat.mul_succ]; omega
  have up : f*a ≤ 16*s := by
    have small : f ≤ 8*s := by dsimp [f]; omega
    rw [show a = (n-1)/f+1 by rfl,Nat.mul_succ]
    omega
  exact ⟨steps,steps.trans_lt (by omega),low,up⟩

def field (d i h : ℕ) := (h / 2^((d+1)*i)) % radix d

theorem read {xs : List ℕ} {i : ℕ} (bounds : ∀ x ∈ xs, x < radix d)
    (atIndex : xs[i]? = some y) : field d i (encode d xs) = y := by
  induction xs generalizing i with
  | nil => simp at atIndex
  | cons x xs ih =>
    have hi := bounds x (by simp)
    cases i with
    | zero =>
      simp at atIndex
      simp [field,encode,Nat.mul_add_mod,Nat.mod_eq_of_lt hi,atIndex.symm]
    | succ i =>
      rw [List.getElem?_cons_succ] at atIndex
      have hp : 0 < radix d := Nat.lt_trans (pos d) (below d)
      rw [field,encode,pow_mul,← radix,pow_succ',← Nat.div_div_eq_div_mul,Nat.mul_add_div hp,
        Nat.div_eq_of_lt hi,Nat.add_zero]
      simpa only [field,pow_mul,radix] using ih (fun u hu => bounds u (by simp [hu])) atIndex

theorem extent {xs : List ℕ} (bounds : ∀ x ∈ xs, x < radix d) :
    encode d xs < radix d ^ xs.length :=
  Nat.lt_of_le_of_lt (fits (fun x hx => Nat.le_sub_one_of_lt (bounds x hx)))
    (repeated_fits (Nat.sub_lt (Nat.lt_trans (pos d) (below d)) (by decide)) _)

end Packed

namespace Page

open Packed
variable {p e x y j b s : ℕ}

def highTable (p : ℕ) (xs : List ℕ) := (xs.map (· / 8^p)).dedup

def short (p : ℕ) (H : List ℕ) (x : ℕ) :=
  8^p * H.indexOf (x/8^p) + x%8^p

def longKey (p : ℕ) (H : List ℕ) (c : ℕ) :=
  8^p * (H[c/8^p]?).getD 0 + c%8^p

theorem known {xs : List ℕ} (p : ℕ) (hx : x ∈ xs) : x/8^p ∈ highTable p xs := by
  simp only [highTable,List.mem_dedup,List.mem_map]
  exact ⟨x,hx,rfl⟩

theorem ordered_table {xs : List ℕ} (p : ℕ) (ord : xs.Pairwise (· < ·)) :
    (highTable p xs).Pairwise (· ≤ ·) :=
  List.Pairwise.sublist (List.dedup_sublist _)
    (ord.map _ (fun _ _ h => Nat.div_le_div_right h.le))

theorem table_length (p : ℕ) (xs : List ℕ) :
    (highTable p xs).length = (tops p xs.toFinset).card := by
  have eq : (highTable p xs).toFinset = tops p xs.toFinset := by
    ext n
    simp [highTable,tops]
  rw [← eq,highTable,List.toFinset_card_of_nodup (List.nodup_dedup _)]

theorem high_order {H : List ℕ} (ord : H.Pairwise (· ≤ ·)) (hx : x ∈ H)
    (hy : y ∈ H) (lt : x < y) : H.indexOf x < H.indexOf y := by
  induction H with
  | nil => simp at hx
  | cons a H ih =>
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp hx with rfl|mem
    · simp [List.indexOf_cons,(beq_eq_false_iff_ne x y).mpr (by omega)]
    have := le x mem
    have mem' : y ∈ H := (List.mem_cons.mp hy).resolve_left (by omega)
    have less := ih tail mem mem'
    by_cases eq : a = x
    · simp [List.indexOf_cons,eq,(beq_eq_false_iff_ne x y).mpr (by omega)]
    · simp [List.indexOf_cons,(beq_eq_false_iff_ne a x).mpr eq,(beq_eq_false_iff_ne a y).mpr (by omega),less]

theorem high_read {H : List ℕ} (h : x ∈ H) : H[H.indexOf x]? = some x := by
  induction H with
  | nil => simp at h
  | cons a H ih =>
    by_cases same : a = x
    · simp [List.indexOf_cons,same]
    · simp [List.indexOf_cons,(beq_eq_false_iff_ne a x).mpr same,
        ih ((List.mem_cons.mp h).resolve_left (Ne.symm same))]

theorem unshort {H : List ℕ} (hx : x/8^p ∈ H) :
    longKey p H (short p H x) = x := by
  have hp : 0 < 8^p := Nat.pow_pos (by decide)
  simp only [longKey,short,Nat.mul_add_div hp,Nat.div_eq_of_lt (Nat.mod_lt x hp),
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_mod]
  rw [high_read hx]
  exact Nat.div_add_mod x _

theorem short_lt {H : List ℕ} (ord : H.Pairwise (· ≤ ·))
    (hx : x/8^p ∈ H) (hy : y/8^p ∈ H) (lt : x < y) :
    short p H x < short p H y := by
  have hp : 0 < 8^p := Nat.pow_pos (by decide)
  rcases (Nat.div_le_div_right (c := 8^p) lt.le).eq_or_lt with eq|diff
  · have xx := Nat.div_add_mod x (8^p)
    have yy := Nat.div_add_mod y (8^p)
    rw [short,short,eq]
    rw [eq] at xx
    omega
  · have h := Nat.mul_le_mul_left (8^p) (show H.indexOf (x/8^p)+1 ≤ H.indexOf (y/8^p) from
      high_order ord hx hy diff)
    have := Nat.mod_lt x hp
    rw [Nat.mul_add,Nat.mul_one] at h
    unfold short
    omega

theorem short_le {H : List ℕ} (ord : H.Pairwise (· ≤ ·))
    (hx : x/8^p ∈ H) (hy : y/8^p ∈ H) :
    short p H x ≤ short p H y ↔ x ≤ y := by
  rcases Nat.lt_trichotomy x y with lt|eq|gt
  · exact iff_of_true (short_lt ord hx hy lt).le lt.le
  · simp [eq]
  · exact iff_of_false (Nat.not_le_of_lt (short_lt ord hy hx gt)) (by omega)

/-- A row is a specification. The stored version uses three packed fields. -/
structure Row where
  start : ℕ
  key : ℕ
  body : ℕ

def rows (p e : ℕ) : ℕ → Pages → List Row
  | _, [] => []
  | b, (x,xs)::R => ⟨b,x,pack p e x xs⟩ :: rows p e (b+(x::xs).length) R

theorem row_info {R : Pages} {r : Row} (hr : r ∈ rows p e b R) :
    r.key ∈ flatten R ∧ b ≤ r.start ∧ r.start < b+(flatten R).length ∧
    ∃ a ∈ R, r.body = pack p e a.1 a.2 := by
  induction R generalizing b with
  | nil => simp [rows] at hr
  | cons a R ih =>
    rcases a with ⟨x,xs⟩
    rw [rows,List.mem_cons] at hr
    rw [show flatten ((x,xs)::R) = (x::xs) ++ flatten R by rfl,List.length_append]
    rcases hr with rfl|tail
    · exact ⟨by simp,le_rfl,by simp; omega,⟨(x,xs),by simp,rfl⟩⟩
    obtain ⟨h,l,u,a,ha,eq⟩ := ih tail
    exact ⟨List.mem_append_right _ h,by omega,by omega,⟨a,by simp [ha],eq⟩⟩

theorem row_count (R : Pages) (p e b : ℕ) : (rows p e b R).length = R.length := by
  induction R generalizing b with
  | nil => rfl
  | cons a R ih => simp [rows,ih]

def latest (f : Row → Bool) (L : List Row) : Option Row :=
  if L.countP f = 0 then none else L[L.countP f - 1]?

theorem latest_none {f : Row → Bool} {L : List Row} :
    latest f L = none ↔ ∀ a ∈ L, ¬ f a = true := by
  rw [← List.countP_eq_zero,latest]
  have := List.countP_le_length f (l := L)
  split
  · simp_all
  · rw [List.getElem?_eq_none_iff]; omega

theorem latest_cons {f : Row → Bool} {a : Row} (h : f a = true) (L : List Row) :
    latest f (a::L) = (latest f L).or (some a) := by
  simp only [latest,List.countP_cons,h,if_true,Nat.add_sub_cancel, Nat.add_eq_zero_iff,
    Nat.one_ne_zero,and_false,if_false]
  have le := List.countP_le_length f (l := L)
  cases hc : L.countP f with
  | zero => simp
  | succ i =>
    rw [hc] at le
    simp [List.getElem?_eq_getElem (show i < L.length from le)]

def lookupKey (e y : ℕ) (r : Row) :=
  (byKey e r.key r.body y).map (r.start + ·)

def lookupOrd (e j : ℕ) (r : Row) :=
  byOrdinal e r.key r.body (j-r.start)

theorem key_rows {R : Pages} (ord : (flatten R).Pairwise (· < ·))
    (ok : ∀ a ∈ R, good p e a) (width : e ≤ p) (y b : ℕ) :
    (latest (fun r => decide (r.key ≤ y)) (rows p e b R)).bind (lookupKey e y) =
      (find y (flatten R)).map (b + ·) := by
  induction R generalizing b with
  | nil => simp [rows,latest,find,flatten]
  | cons a R ih =>
    rcases a with ⟨x,xs⟩
    have eq : flatten ((x,xs)::R) = (x::xs) ++ flatten R := rfl
    obtain ⟨left,right,sep⟩ := List.pairwise_append.mp (eq ▸ ord : ((x::xs) ++ flatten R).Pairwise (· < ·))
    let f := fun r : Row => decide (r.key ≤ y)
    by_cases le : x ≤ y
    · have tail := ih right (fun a h => ok a (List.mem_cons_of_mem _ h)) (b+(x::xs).length)
      rw [rows,latest_cons (by simpa using le),eq]
      cases h : latest f (rows p e (b+(x::xs).length) R) with
      | none =>
        have h' : latest (fun r => decide (r.key ≤ y)) (rows p e (b+(x::xs).length) R) = none := h
        rw [h'] at tail
        have miss : y ∉ flatten R := by
          intro hy
          simp [find,hy] at tail
        simp only [Option.or,Option.bind,lookupKey,local_rank left width (ok _ (by simp)),
          find,List.mem_append,miss,or_false]
        split
        · next hy => rw [index_append,if_pos hy]
        · rfl
      | some r =>
        have h' : latest (fun r => decide (r.key ≤ y)) (rows p e (b+(x::xs).length) R) = some r := h
        have other : ¬ (∀ z ∈ rows p e (b+(x::xs).length) R, ¬ f z = true) :=
          fun bad => by have a := latest_none.mpr bad; rw [h] at a; contradiction
        push_neg at other
        obtain ⟨z,hz,zy⟩ := other
        have miss : y ∉ x::xs := fun m =>
          Nat.not_le_of_lt (sep y m z.key (row_info hz).1) (of_decide_eq_true zy)
        rw [h'] at tail
        simp only [Option.or,find,List.mem_append,miss,false_or,index_append,if_false] at tail ⊢
        split
        · next hm => simpa [hm,Nat.add_assoc] using tail
        · next hm => simpa [hm] using tail
    · have miss : ∀ t ∈ flatten ((x,xs)::R), ¬ t ≤ y := by
        have e' : ∀ z ∈ xs ++ flatten R, x < z := (List.pairwise_cons.mp ord).1
        intro z hz
        rcases List.mem_cons.mp hz with rfl|h
        · exact le
        · have := e' z h; omega
      have empty : latest f (rows p e b ((x,xs)::R)) = none :=
        latest_none.mpr (fun r hr test => miss r.key (row_info hr).1 (of_decide_eq_true test))
      have no : y ∉ flatten ((x,xs)::R) := fun m => miss y m le_rfl
      simp [f] at empty
      rw [empty]
      simp [find,no]

theorem ord_rows {R : Pages} (ord : (flatten R).Pairwise (· < ·))
    (ok : ∀ a ∈ R, good p e a) (width : e ≤ p) (j b : ℕ)
    (lo : b ≤ j) (hi : j < b + (flatten R).length) :
    (latest (fun r => decide (r.start ≤ j)) (rows p e b R)).bind (lookupOrd e j) =
      (flatten R)[j-b]? := by
  induction R generalizing b with
  | nil => simp [flatten] at hi; omega
  | cons a R ih =>
    rcases a with ⟨x,xs⟩
    have eq : flatten ((x,xs)::R) = (x::xs) ++ flatten R := rfl
    obtain ⟨left,right,_⟩ := List.pairwise_append.mp (eq ▸ ord : ((x::xs) ++ flatten R).Pairwise (· < ·))
    rw [rows,latest_cons (by simpa using lo),eq]
    rw [eq,List.length_append] at hi
    by_cases h : j-b < (x::xs).length
    · have no : latest (fun r => decide (r.start ≤ j)) (rows p e (b+(x::xs).length) R) = none := by
        apply latest_none.mpr
        intro a ha hh
        have := (row_info ha).2.1
        have := of_decide_eq_true hh
        omega
      rw [no,List.getElem?_append_left h]
      exact local_select left width (ok _ (by simp)) _
    · have tail := ih right (fun a ha => ok a (List.mem_cons_of_mem _ ha))
        (b+(x::xs).length) (by omega) (by omega)
      rw [List.getElem?_append_right (Nat.le_of_not_lt h),Nat.sub_sub]
      cases hx : latest (fun r => decide (r.start ≤ j)) (rows p e (b+(x::xs).length) R) with
      | some r =>
        rw [hx] at tail
        exact tail
      | none =>
        rw [hx] at tail
        have t := List.getElem?_eq_none_iff.mp (show
            (flatten R)[j-(b+(x::xs).length)]? = none from tail.symm)
        omega

structure Store where
  size : ℕ
  n : ℕ
  high : List ℕ
  heads : ℕ
  starts : ℕ
  bodies : ℕ

def keys (p : ℕ) (H : List ℕ) (L : List Row) :=
  L.map (fun r => short p H r.key)

def store (p e s : ℕ) (H : List ℕ) (L : List Row) : Store where
  size := s
  n := L.length
  high := H
  heads := encode (4*p+7) (keys p H L)
  starts := encode (4*p+7) (L.map Row.start)
  bodies := encode (16*e-1) (L.map Row.body)

def Store.read (A : Store) (p e i : ℕ) : Row where
  key := longKey p A.high (field (4*p+7) i A.heads)
  start := field (4*p+7) i A.starts
  body := field (16*e-1) i A.bodies

def Store.route (A : Store) (p e code : ℕ) : Option Row :=
  if code = 0 then none else some (A.read p e (code-1))

def Store.probe (A : Store) (p e y : ℕ) : Option ℕ :=
  if y / 8^p ∈ A.high then
    let code := rank (4*p+7) A.n A.heads (short p A.high y)
    (A.route p e code).bind (lookupKey e y)
  else none

def Store.select (A : Store) (p e j : ℕ) : Option ℕ :=
  if j < A.size then
    let code := rank (4*p+7) A.n A.starts j
    (A.route p e code).bind (lookupOrd e j)
  else none

structure Valid (p e s : ℕ) (H : List ℕ) (L : List Row) : Prop where
  scale : s < 2^(p+1)
  count : L.length ≤ s
  order : H.Pairwise (· ≤ ·)
  few : H.length < 10
  known : ∀ r ∈ L, r.key/8^p ∈ H
  number : ∀ r ∈ L, r.start < s
  body : ∀ c ∈ L.map Row.body, c < radix (16*e-1)

variable {L : List Row} {H : List ℕ}

theorem Valid.size (ok : Valid p e s H L) : s < 2^(4*p+7) := by
  have := (header ok.scale 0 (by decide) 0).2
  omega

theorem Valid.small (ok : Valid p e s H L) (h : y/8^p ∈ H) : short p H y < 2^(4*p+7) := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some.mp (high_read h)
  rw [short,Nat.mul_comm]
  exact (header ok.scale _ (lt.trans ok.few) _).1

theorem Valid.heads (ok : Valid p e s H L) : ∀ z ∈ keys p H L, z < 2^(4*p+7) := by
  intro z hz
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
  exact ok.small (ok.known r hr)

theorem Valid.starts (ok : Valid p e s H L) : ∀ z ∈ L.map Row.start, z < 2^(4*p+7) := by
  intro z hz
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
  exact (ok.number r hr).trans ok.size

/-- Recover one full row by slicing the three arrays. -/
theorem Valid.fetch (ok : Valid p e s H L) {i : ℕ} {r : Row} (h : L[i]? = some r) :
    (store p e s H L).read p e i = r := by
  have hh : (keys p H L)[i]? = some (short p H r.key) := by
    simp [keys,List.getElem?_map,h]
  have hs : (L.map Row.start)[i]? = some r.start := by simp [List.getElem?_map,h]
  have hb : (L.map Row.body)[i]? = some r.body := by simp [List.getElem?_map,h]
  simp only [Store.read,store,Packed.read (fun z hz => (ok.heads z hz).trans (below _)) hh,
    Packed.read (fun z hz => (ok.starts z hz).trans (below _)) hs,Packed.read ok.body hb,
    unshort (ok.known r (List.getElem?_mem h))]

theorem Valid.locate (ok : Valid p e s H L) (f : Row → Bool) :
    (store p e s H L).route p e (L.countP f) = latest f L := by
  rw [Store.route,latest]
  split
  · rfl
  next nz =>
    have := List.countP_le_length f (l := L)
    obtain ⟨r,h⟩ : ∃ r, L[L.countP f-1]? = some r :=
      ⟨_,List.getElem?_eq_getElem (by omega)⟩
    rw [ok.fetch h,h]

theorem Valid.key_rank (ok : Valid p e s H L) (hy : y/8^p ∈ H) :
    rank (4*p+7) L.length (encode (4*p+7) (keys p H L)) (short p H y) =
      L.countP (fun r => decide (r.key ≤ y)) := by
  have eq : (keys p H L).length = L.length := by simp [keys]
  have ans := rank_correct ok.heads (by rw [eq]; exact ok.count.trans_lt ok.size) (ok.small hy)
  rw [eq,keys,List.countP_map] at ans
  rw [keys,ans]
  apply List.countP_congr
  intro r hr
  simp [short_le ok.order (ok.known r hr) hy]

theorem Valid.ord_rank (ok : Valid p e s H L) (hj : j < s) :
    rank (4*p+7) L.length (encode (4*p+7) (L.map Row.start)) j =
      L.countP (fun r => decide (r.start ≤ j)) := by
  have ans := rank_correct ok.starts
    (by rw [List.length_map]; exact ok.count.trans_lt ok.size) (hj.trans ok.size)
  rw [List.length_map,List.countP_map] at ans
  exact ans

/-- The high-part table is separate. All remaining data for the searches
are three nonnegative integers, each with one fixed-width field per page. -/
def Store.fits (A : Store) (p e : ℕ) : Prop :=
  A.heads < 2^((4*p+8)*A.n) ∧ A.starts < 2^((4*p+8)*A.n) ∧
  A.bodies < 2^(16*e*A.n)

theorem Valid.extent (ok : Valid p e s H L) (posE : 0 < e) :
    (store p e s H L).fits p e := by
  have head := Packed.extent (fun z hz => (ok.heads z hz).trans (below _))
  have start := Packed.extent (fun z hz => (ok.starts z hz).trans (below _))
  have code := Packed.extent ok.body
  simp only [keys,radix, List.length_map,← pow_mul,show 16*e-1+1=16*e by omega]
    at head start code
  exact ⟨head,start,code⟩

def indexData (p e x : ℕ) (xs : List ℕ) :=
  store p e (x::xs).length (highTable p (x::xs)) (rows p e 0 (pages p e x xs))

theorem valid {xs : List ℕ} (ord : (x::xs).Pairwise (· < ·))
    (cost : price p (x::xs).toFinset ≤ 5*s) (n : (x::xs).length ≤ s)
    (bound : s < 2^(p+1)) (posE : 0 < e) :
    Valid p e (x::xs).length (highTable p (x::xs)) (rows p e 0 (pages p e x xs)) := by
  obtain ⟨same,ok,_⟩ := directory ord cost e
  refine ⟨n.trans_lt bound,?_,ordered_table p ord,?_,?_,?_,?_⟩
  · rw [row_count]
    simpa only [same] using slots (pages p e x xs)
  · rw [table_length]
    exact high_count cost bound
  · intro r hr
    exact known p (same ▸ (row_info hr).1)
  · intro r hr
    simpa only [same,Nat.zero_add] using (row_info hr).2.2.1
  · intro z hz
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
    obtain ⟨a,ha,eq⟩ := (row_info hr).2.2.2
    rw [eq,radix,show 16*e-1+1 = 16*e by omega]
    have o : (flatten (pages p e x xs)).Pairwise (· < ·) := by rwa [same]
    exact (body_bound (within o a ha) (ok _ ha)).1

theorem indexed {xs : List ℕ} (ord : (x::xs).Pairwise (· < ·))
    (cost : price p (x::xs).toFinset ≤ 5*s) (n : (x::xs).length ≤ s)
    (bound : s < 2^(p+1)) (posE : 0 < e) (width : e ≤ p) :
    let A := indexData p e x xs
    A.high.length < 10 ∧ A.n ≤ s ∧ A.fits p e ∧
    (∀ y, A.probe p e y = find y (x::xs)) ∧
    (∀ j, A.select p e j = (x::xs)[j]?) := by
  obtain ⟨same,ok,_⟩ := directory ord cost e
  have o : (flatten (pages p e x xs)).Pairwise (· < ·) := by rwa [same]
  have v := valid ord cost n bound posE
  refine ⟨v.few,v.count.trans n,v.extent posE,?_,?_⟩
  · intro y
    simp only [Store.probe,indexData]
    split
    next hy =>
      have hit := key_rows o ok width y 0
      simp only [same,Nat.zero_add] at hit
      rw [show (fun n : ℕ => n) = id by rfl,Option.map_id] at hit
      simp only [store] at hy
      have k := v.key_rank hy
      exact (congrArg (fun a => a.bind (lookupKey e y))
        (Eq.trans (congrArg (Store.route (indexData p e x xs) p e) k)
          (v.locate _))).trans hit
    next hy =>
      have miss : y ∉ x::xs := fun h => hy (known p h)
      simp [find,miss]
  · intro j
    simp only [Store.select,indexData]
    split
    next hj =>
      have correct := ord_rows o ok width j 0 (by omega) (by simpa only [same,Nat.zero_add] using hj)
      simp only [same,Nat.sub_zero] at correct
      have k := v.ord_rank hj
      exact (congrArg (fun a => a.bind (lookupOrd e j))
        (Eq.trans (congrArg (Store.route (indexData p e x xs) p e) k)
          (v.locate _))).trans correct
    next hj => exact (List.getElem?_eq_none (Nat.le_of_not_lt hj)).symm

theorem packed_index {xs : List ℕ} (ord : (x::xs).Pairwise (· < ·))
    (size : (x::xs).length = s) (two : 2 ≤ s)
    (cost : price s.log2 (x::xs).toFinset ≤ 5*s) :
    let p := s.log2
    let e := max 1 (p/128)
    let A := indexData p e x xs
    A.high.length < 10 ∧ A.n ≤ s ∧ A.n*(2*(4*p+8)+16*e) ≤ 12480*s ∧
    A.fits p e ∧ (∀ y, A.probe p e y = find y (x::xs)) ∧
    (∀ j, A.select p e j = (x::xs)[j]?) := by
  have nz : s ≠ 0 := by omega
  have high : s < 2^(s.log2+1) := (Nat.log2_lt nz).mp (by omega)
  have pos : 0 < s.log2 := by
    by_contra! h
    have := (Nat.log2_lt (n := s) (k := 1) nz).mp (by omega)
    omega
  obtain ⟨few,count,rest⟩ := indexed ord cost size.le high
    (e := max 1 (s.log2/128)) (by omega) (by omega)
  refine ⟨few,count,?_,rest⟩
  simp only [indexData,store,row_count]
  exact (checked ord size two cost).2.2.1

/-! Fixed reservations also cover an index under construction. The
capacity s is independent of the number of keys already appended. -/

def reserve (s e : ℕ) := min s (1 + 5*s/e)

theorem reservation {xs : List ℕ} (ord : (x::xs).Pairwise (· < ·))
    (cost : price p (x::xs).toFinset ≤ 5*s) (size : (x::xs).length ≤ s)
    (pos : 0 < e) : (indexData p e x xs).n ≤ reserve s e := by
  obtain ⟨same,_,fee⟩ := directory ord cost e
  simp only [indexData,store,row_count,reserve]
  refine le_min ?_ ?_
  · have h := slots (pages p e x xs)
    rw [same] at h
    exact h.trans size
  · generalize (pages p e x xs).length = a at fee ⊢
    cases a with
    | zero => exact Nat.zero_le _
    | succ a =>
      rw [Nat.mul_succ,Nat.mul_comm e a] at fee
      have := (Nat.le_div_iff_mul_le pos).mpr (show a * e ≤ 5*s by omega)
      omega

theorem reserved_bits (cap : p ≤ s) (pos : 0 < s) :
    let e := max 1 (p/128)
    reserve s e * (2*(4*p+8)+16*e) ≤ 12480*s := by
  let e := max 1 (p/128)
  have small : e ≤ s := by dsimp [e]; omega
  have w : 2*(4*p+8)+16*e ≤ 2080*e := by dsimp [e]; omega
  have h := Nat.mul_le_mul_right e (min_le_right s (1+5*s/e))
  rw [Nat.add_mul, Nat.one_mul] at h
  have fee : reserve s e * e ≤ 6*s := h.trans (by have := Nat.div_mul_le_self (5*s) e; omega)
  have bd := Nat.mul_le_mul_left (reserve s e) w
  rw [Nat.mul_left_comm] at bd
  exact bd.trans (by omega)

/-- The three possibly unfinished indexes have the same fixed capacity.
There are ten bitmaps, eight short counters including the four scores,
one previous address, and a bit distinguishing an untouched record.
Each index reserves space for nine high parts and its last key. -/
def stride (t : ℕ) :=
  let s := 8*t
  let p := s.log2
  let e := max 1 (p/128)
  let c := p+6
  let bits := reserve s e * (2*(4*p+8)+16*e)
  1 + 8*c + 646*t + 3*(1 + 4*c + 60*t + bits)

/-- Width of the specified fields, conditional on the algorithm keeping
the stated kinds of counters. No bound on a RAM interpreter is assumed. -/
theorem stride_bound {t : ℕ} (one : 1 ≤ t) :
    let s := 8*t
    20*s < 2^(s.log2+6) ∧ s*8^t ≤ 2^(6*t) ∧ stride t ≤ 300530*t := by
  let s := 8*t
  have ps : 0 < s := by dsimp [s]; omega
  have high : s < 2^(s.log2+1) := (Nat.log2_lt ps.ne').mp (by omega)
  have wt : t < 2^t := by
    clear high ps s one
    induction t with
    | zero => decide
    | succ t ih => rw [pow_succ]; omega
  have hh : s.log2 < t+3 := (Nat.log2_lt ps.ne').mpr (by
    rw [pow_add,show (2:ℕ)^3 = 8 by decide]; dsimp [s]; omega)
  have low : s.log2 ≤ s := scale ((Nat.le_log2 ps.ne').mp (le_refl _))
  have fee := reserved_bits low ps
  refine ⟨?_,?_,?_⟩
  · change 20*s < 2^(s.log2+6)
    rw [pow_succ] at high
    rw [pow_add,show (2:ℕ)^6 = 64 by decide]; omega
  · have key : 8*t ≤ 8^t := by
      clear high low hh wt fee ps s
      induction t with
      | zero => decide
      | succ t ih =>
        cases t with
        | zero => decide
        | succ t =>
          have h := ih (by omega)
          rw [pow_succ]
          omega
    have cap := Nat.mul_le_mul_right (8^t) key
    rw [show (2:ℕ)^(6*t) = 8^t*8^t by
      rw [show 6*t=3*t+3*t by omega,pow_add,pow_mul]; rfl]
    exact cap
  · dsimp only [stride]
    dsimp [s] at hh fee
    omega

end Page
end MissingItems.Wide
