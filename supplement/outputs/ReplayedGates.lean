import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Fintype.Pi


/- Online missing items.
   The separate MissingItems namespace below verifies the bit bounds. -/
namespace ReplayedGates
open Finset

def parents (A : Finset ℕ) := A.image (fun x => x / 4)

/-- Count occupied nodes, including the roots of the forest. -/
def nodes : ℕ → Finset ℕ → ℕ
  | 0, A => A.card
  | d+1, A => A.card + nodes d (parents A)

def children (A : Finset ℕ) :=
  (A ×ˢ (univ : Finset (Fin 4))).image (fun p => p.1 * 4 + p.2.val)

theorem childCount (A : Finset ℕ) : (children A).card = A.card * 4 := by
  unfold children
  rw [card_image_of_injective, card_product, card_univ, Fintype.card_fin]
  rintro ⟨a,i⟩ ⟨b,j⟩ e
  change a * 4 + i.val = b * 4 + j.val at e
  exact Prod.ext (show a = b by omega) (show i = j from Fin.ext (by omega))

theorem parentMem {A : Finset ℕ} {x : ℕ} (hx : x ∈ children A) : x / 4 ∈ A := by
  obtain ⟨⟨a,i⟩,ha,rfl⟩ := mem_image.mp hx
  have t : (a*4+i.val)/4 = a := by omega
  change (a*4+i.val)/4 ∈ A
  rw [t]
  exact (mem_product.mp ha).1

theorem orderedHalves (S : Finset ℕ) (b : ℕ) (hs : 2*b ≤ S.card) :
    ∃ L R : Finset ℕ, L ⊆ S ∧ R ⊆ S ∧ L.card = b ∧ R.card = b ∧
        ∀ x ∈ L, ∀ y ∈ R, x < y := by
  let e := S.orderEmbOfFin (rfl : S.card = S.card)
  let f : Fin b → Fin S.card := fun i => ⟨i.val, by omega⟩
  let g : Fin b → Fin S.card := fun i => ⟨b+i.val, by omega⟩
  have fi : Function.Injective f := by
    intro x y he
    have hh := congrArg Fin.val he
    exact Fin.ext hh
  have gi : Function.Injective g := by
    intro x y he
    have hh : b+x.val = b+y.val := congrArg Fin.val he
    exact Fin.ext (by omega)
  refine ⟨univ.image (e ∘ f), univ.image (e ∘ g), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact orderEmbOfFin_mem S rfl (f i)
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact orderEmbOfFin_mem S rfl (g i)
  · rw [card_image_of_injective _ (e.injective.comp fi), card_univ, Fintype.card_fin]
  · rw [card_image_of_injective _ (e.injective.comp gi), card_univ, Fintype.card_fin]
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    apply e.strictMono
    change i.val < b+j.val
    omega

/-- At most one shared prefix per old level for two ordered groups. -/
theorem sharing (d : ℕ) (L R A : Finset ℕ) (l : L ⊆ A) (r : R ⊆ A)
    (ord : ∀ x ∈ L, ∀ y ∈ R, x ≤ y) :
    nodes d L + nodes d R ≤ nodes d A + d + 1 := by
  induction d generalizing L R A
  all_goals
    have inter : (L ∩ R).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨xl,xr⟩ := mem_inter.mp hx
      obtain ⟨yl,yr⟩ := mem_inter.mp hy
      exact le_antisymm (ord x xl y yr) (ord y yl x xr)
    have uni := card_le_card (union_subset l r)
    have eqn := card_union_add_card_inter L R
    have cnt : L.card + R.card ≤ A.card + 1 := by omega
  · simpa only [nodes,Nat.add_zero] using cnt
  rename_i t ih
  have po : ∀ x ∈ parents L, ∀ y ∈ parents R, x ≤ y := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact Nat.div_le_div_right (ord a ha b hb)
  have sub := ih (parents L) (parents R) (parents A) (image_mono _ l) (image_mono _ r) po
  simp only [nodes]
  omega

/-- Against any batch blocking at most b child cells, retain b live cells
    and keep the entire prefix forest within a linear bound. -/
theorem thin (d b : ℕ) (A blocked : Finset ℕ) (ca : A.card = b)
    (bound : nodes d A ≤ 2*b + d) (cb : blocked.card ≤ b) :
    ∃ B : Finset ℕ, B ⊆ children A \ blocked ∧ B.card = b ∧
      nodes (d+1) B ≤ 2*b + (d+1) := by
  have lower := le_card_sdiff blocked (children A)
  rw [childCount, ca] at lower
  obtain ⟨L,R,l,r,lc,rc,ord⟩ :=
    orderedHalves (children A \ blocked) b (by omega)
  have sub : ∀ S, S ⊆ children A \ blocked → parents S ⊆ A := by
    intro S h x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact parentMem (mem_sdiff.mp (h hy)).1
  have po : ∀ x ∈ parents L, ∀ y ∈ parents R, x ≤ y := by
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact Nat.div_le_div_right (ord u hu v hv).le
  have e := sharing d (parents L) (parents R) A (sub L l) (sub R r) po
  by_cases h : nodes (d+1) L ≤ 2*b + (d+1)
  · exact ⟨L,l,lc,h⟩
  · refine ⟨R,r,rc,?_⟩
    simp only [nodes] at h ⊢
    omega

/-- Project all previously seen addresses into the current cells. -/
def clean (t : ℕ) (A past : Finset ℕ) : Prop :=
  ∀ x ∈ past, x / 4^t ∉ A

/-- A strategy chooses the next forest only after seeing the current
    batch. The child selection needs only the current frontier and hits. -/
def wins (b : ℕ) : ℕ → ℕ → Finset ℕ → Finset ℕ → Prop
  | 0, d, A, past => ∃ x ∈ A, x < b*4^d ∧ x ∉ past
  | t+1, d, A, past => ∀ batch : Finset ℕ, batch.card ≤ b →
      ∃ B : Finset ℕ, B.card = b ∧ nodes (d+1) B ≤ 2*b + (d+1) ∧
        B ⊆ children A ∧ wins b t (d+1) B (past ∪ batch)

theorem strategy (b : ℕ) (pos : 0 < b) (t d : ℕ) (A past : Finset ℕ)
    (ca : A.card = b) (size : nodes d A ≤ 2*b+d)
    (small : ∀ x ∈ A, x < b * 4^d) (fresh : clean t A past) :
    wins b t d A past := by
  induction t generalizing d A past with
  | zero =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
    refine ⟨x,hx,small x hx,?_⟩
    intro old
    have no := fresh x old
    simp only [Nat.pow_zero, Nat.div_one] at no
    exact no hx
  | succ t ih =>
    intro batch h
    let hits := batch.image (fun x => x / 4^t)
    have hb : hits.card ≤ b := card_image_le.trans h
    obtain ⟨B,sel,cc,sz⟩ := thin d b A hits ca size hb
    have sub : B ⊆ children A := fun _ hx => (mem_sdiff.mp (sel hx)).1
    refine ⟨B,cc,sz,sub,ih (d+1) B (past ∪ batch) cc sz ?_ ?_⟩
    · intro x hx
      have p := small (x / 4) (parentMem (sub hx))
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mp p
    · intro x hx bad
      rcases mem_union.mp hx with prior|recent
      · have p := parentMem (sub bad)
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ] at p
        exact fresh x prior p
      · apply (mem_sdiff.mp (sel bad)).2
        exact mem_image.mpr ⟨x,recent,rfl⟩

theorem forest (b t : ℕ) (pos : 0 < b) :
    wins b t 0 (range b) ∅ := by
  apply strategy b pos
  · exact card_range b
  · simp [nodes]
    omega
  · simp
  · simp [clean]

section MissingSet
variable {X : Type} [Fintype X] [DecidableEq X]

/-- If f always selects an absent symbol, some set of size t+1 admits
    no deletion preserving the answers to all extensions of size ≤ t. -/
theorem indispensable (t : ℕ) (f : Finset X → X)
    (fresh : ∀ S, S.card ≤ 2*t+1 → f S ∉ S) :
    ∃ C : Finset X, C.card = t+1 ∧
      ∀ D, D ⊂ C → ∃ T : Finset X, T.card ≤ t ∧ f (C ∪ T) ≠ f (D ∪ T) := by
  by_contra bad
  have reduce (U : Finset X) (h : U.card ≤ t+1) :
      ∃ V : Finset X, V.card ≤ t ∧ ∀ T : Finset X, T.card ≤ t → f (U ∪ T) = f (V ∪ T) := by
    by_cases small : U.card ≤ t
    · exact ⟨U, small, fun _ _ => rfl⟩
    by_contra no
    refine bad ⟨U, by omega, ?_⟩
    intro V hv
    have lower := card_lt_card hv
    by_contra eq
    exact no ⟨V, by omega, fun T ht => Classical.byContradiction (fun ne => eq ⟨T,ht,ne⟩)⟩
  let small := (univ : Finset X).powerset.filter (fun S => S.card ≤ t)
  have mem (S : Finset X) : S ∈ small ↔ S.card ≤ t := by simp [small]
  let reach (S : Finset X) := small.image (fun T => f (S ∪ T))
  have nil : (∅ : Finset X) ∈ small := (mem _).2 (by simp)
  obtain ⟨S,hs,opt⟩ := exists_min_image small (fun A => (reach A).card) ⟨∅,nil⟩
  have cs := (mem S).1 hs
  let x := f S
  have xin : x ∈ reach S := mem_image.mpr ⟨∅,nil,by simp [x]⟩
  have one := (card_insert_le x S).trans (Nat.add_le_add_right cs 1)
  obtain ⟨V,cv,v⟩ := reduce (insert x S) one
  have strict : reach V ⊂ reach S := by
    constructor
    · intro y hy
      obtain ⟨T,ht,rfl⟩ := mem_image.mp hy
      have ct := (mem T).1 ht
      obtain ⟨W,cw,w⟩ := reduce (insert x T) ((card_insert_le x T).trans (Nat.add_le_add_right ct 1))
      refine mem_image.mpr ⟨W,(mem W).2 cw,?_⟩
      change f (S ∪ W) = f (V ∪ T)
      rw [← v T ct, union_comm S W, ← w S cs, insert_union, insert_union, union_comm T S]
    · intro larger
      obtain ⟨T,ht,e⟩ := mem_image.mp (larger xin)
      have ct := (mem T).1 ht
      have both := card_union_le (insert x S) T
      have avoid := fresh (insert x S ∪ T) (by omega)
      rw [v T ct, show f (V ∪ T) = x from e] at avoid
      exact avoid (mem_union_left T (mem_insert_self _ _))
  exact (Nat.not_lt_of_ge (opt V ((mem V).2 cv))) (card_lt_card strict)

/-- A deterministic stream machine need only answer on words of length r.
    If its answer depends only on the set, every level of the Boolean
    lattice on t+1 letters embeds in its states, separately, for 2t+2 ≤ r. -/
theorem canonicalStates {Q : Type} [Fintype Q] (t r j : ℕ) (room : 2*t+2 ≤ r)
    (pad : X) (step : Q → X → Q) (start : Q) (out : Q → X) (answer : Finset X → X)
    (correct : ∀ w : List X, w.length = r →
      out (w.foldl step start) = answer w.toFinset ∧ answer w.toFinset ∉ w.toFinset) :
    (t+1).choose j ≤ Fintype.card Q := by
  let f (U : Finset X) := answer (insert pad U)
  have padded (w : List X) (short : w.length < r) :
      out ((List.replicate (r - w.length) pad).foldl step (w.foldl step start)) = f w.toFinset ∧
      f w.toFinset ∉ w.toFinset := by
    have h := correct (w ++ List.replicate (r - w.length) pad) (by
      rw [List.length_append,List.length_replicate]
      omega)
    have seteq : (w ++ List.replicate (r - w.length) pad).toFinset = insert pad w.toFinset := by
      ext x
      simp [List.mem_replicate,show r - w.length ≠ 0 by omega,or_comm]
    rw [seteq,List.foldl_append] at h
    exact ⟨h.1,fun mem => h.2 (mem_insert_of_mem mem)⟩
  have fresh (U : Finset X) (h : U.card ≤ 2*t+1) : f U ∉ U := by
    have p := (padded U.toList (by rw [length_toList]; omega)).2
    simpa using p
  obtain ⟨C,cc,key⟩ := indispensable t f fresh
  let state (A : Finset X) := A.toList.foldl step start
  have sub (A B : Finset X) (a : A ⊆ C) (b : B ⊆ C) (len : A.card = B.card)
      (eq : state A = state B) : A ⊆ B := by
    intro x hx
    by_contra no
    have less : B ∪ (C \ A) ⊂ C := by
      refine ⟨union_subset b sdiff_subset,?_⟩
      intro all
      rcases mem_union.mp (all (a hx)) with hb|h
      · exact no hb
      · exact (mem_sdiff.mp h).2 hx
    obtain ⟨T,ct,ne⟩ := key _ less
    let v := (C \ A).toList ++ T.toList
    have sum := card_sdiff_add_card_eq_card a
    have short : (A.toList ++ v).length < r := by
      simp only [v,List.length_append,length_toList]
      omega
    have same : (A.toList ++ v).length = (B.toList ++ v).length := by simp [len]
    have pa := (padded _ short).1
    have pb := (padded (B.toList ++ v) (by omega)).1
    change A.toList.foldl step start = B.toList.foldl step start at eq
    rw [same,List.foldl_append,eq] at pa
    rw [List.foldl_append] at pb
    have ident := pa.symm.trans pb
    simp only [v,List.toFinset_append,toList_toFinset,← union_assoc,union_sdiff_of_subset a] at ident
    exact ne ident
  have inj : Function.Injective (fun A : ↥(C.powersetCard j) => state A.val) := by
    intro A B eq
    obtain ⟨ha,ca⟩ := mem_powersetCard.mp A.property
    obtain ⟨hb,cb⟩ := mem_powersetCard.mp B.property
    have size := ca.trans cb.symm
    exact Subtype.ext (eq_of_subset_of_card_le (sub _ _ ha hb size eq) size.ge)
  have bound := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe,card_powersetCard,cc] at bound
  exact bound

end MissingSet

end ReplayedGates

open Finset ReplayedGates
namespace MissingItems

/- Single-symbol machine. The proof uses only finite state and readout
   maps. A last, partial phase can also mark the leaves themselves. -/
noncomputable section

structure State where
  d : ℕ
  i : ℕ
  A : Finset ℕ
  H : Finset ℕ

def cells (t d : ℕ) (A : Finset ℕ) : Finset ℕ :=
  if d < t then children A else A

def Fits (b d : ℕ) (A : Finset ℕ) := ∀ x ∈ A, x < b * 4^d

structure Valid (b t : ℕ) (q : State) : Prop where
  depth : q.d ≤ t
  phase : q.i < b
  count : q.A.card = b
  size : nodes q.d q.A ≤ 2*b + q.d
  fits : Fits b q.d q.A
  inside : q.H ⊆ cells t q.d q.A
  few : q.H.card ≤ q.i

def Clear (t : ℕ) (q : State) (w : List ℕ) : Prop :=
  ∀ x ∈ w, x / 4^(t-(q.d+1)) ∉ cells t q.d q.A \ q.H

def start (b : ℕ) : State := ⟨0,0,range b,∅⟩

theorem startOK {b : ℕ} (pos : 0 < b) (t : ℕ) : Valid b t (start b) := by
  constructor <;> simp [start,nodes,Fits] <;> omega

theorem kidsFit {b d : ℕ} {A : Finset ℕ} (fit : Fits b d A) :
    Fits b (d+1) (children A) := by
  intro x hx
  have p := fit _ (parentMem hx)
  rw [Nat.pow_succ, ← Nat.mul_assoc]
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mp p

theorem canChoose (b t : ℕ) (q : State) (ok : Valid b t q) :
    ∃ y ∈ cells t q.d q.A \ q.H, y < b * 4^(min t (q.d+1)) := by
  have fact : b ≤ (cells t q.d q.A).card ∧ Fits b (min t (q.d+1)) (cells t q.d q.A) := by
    unfold cells
    split
    · rename_i h
      rw [min_eq_right h,childCount,ok.count]
      exact ⟨by omega,kidsFit ok.fits⟩
    · rename_i h
      have e := ok.depth
      rw [show t = q.d by omega,min_eq_left (by omega),ok.count]
      exact ⟨le_rfl,ok.fits⟩
  have enough := le_card_sdiff q.H (cells t q.d q.A)
  have hi := ok.few
  have small := ok.phase
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (cells t q.d q.A \ q.H).card by omega)
  exact ⟨y,hy,fact.2 y (mem_sdiff.mp hy).1⟩

def answer (b t : ℕ) (q : State) : ℕ := by
  classical
  exact if h : Valid b t q then
      (canChoose b t q h).choose * 4^(t-(q.d+1)) else 0

theorem answerOK {b t : ℕ} {q : State} {w : List ℕ}
    (ok : Valid b t q) (fresh : Clear t q w) :
    answer b t q < b * 4^t ∧ answer b t q ∉ w := by
  classical
  rw [answer,dif_pos ok]
  have h := (canChoose b t q ok).choose_spec
  have pos : 0 < 4^(t-(q.d+1)) := Nat.pow_pos (by decide)
  constructor
  · have bound := Nat.mul_lt_mul_of_pos_right h.2 pos
    rwa [Nat.mul_assoc b, ← Nat.pow_add,show min t (q.d+1) + (t-(q.d+1)) = t by omega] at bound
  · intro mem
    have nope := fresh _ mem
    rw [Nat.mul_div_cancel _ pos] at nope
    exact nope h.1

def chooseNext (b d : ℕ) (A H : Finset ℕ) : Finset ℕ := by
  classical
  exact if h : A.card = b ∧ nodes d A ≤ 2*b+d ∧ H.card ≤ b
    then (thin d b A H h.1 h.2.1 h.2.2).choose else ∅

def mark (t : ℕ) (q : State) (x : ℕ) :=
  insert (x / 4^(t-(q.d+1))) q.H ∩ cells t q.d q.A

def step (b t : ℕ) (q : State) (x : ℕ) : State :=
  if q.i + 1 < b then ⟨q.d,q.i+1,q.A,mark t q x⟩
  else ⟨q.d+1,0,chooseNext b q.d q.A (mark t q x),∅⟩

theorem markOK {b t : ℕ} {q : State} {w : List ℕ} (x : ℕ)
    (ok : Valid b t q) (fresh : Clear t q w) :
    (mark t q x).card ≤ q.i+1 ∧
    ∀ y ∈ w ++ [x], y / 4^(t-(q.d+1)) ∉ cells t q.d q.A \ mark t q x := by
  constructor
  · exact (card_le_card inter_subset_left).trans
      ((card_insert_le _ _).trans (Nat.add_le_add_right ok.few 1))
  · intro y hy bad
    obtain ⟨hc,hn⟩ := mem_sdiff.mp bad
    apply hn
    refine mem_inter.mpr ⟨?_,hc⟩
    rcases List.mem_append.mp hy with past|last
    · apply mem_insert_of_mem
      by_contra missing
      exact fresh y past (mem_sdiff.mpr ⟨hc,missing⟩)
    · rw [List.mem_singleton.mp last]
      exact mem_insert_self _ _

theorem stepOK {b t : ℕ} {q : State} {w : List ℕ} (x : ℕ)
    (ok : Valid b t q) (fresh : Clear t q w) (clock : w.length = q.d*b+q.i)
    (room : w.length+1 < (t+1)*b) :
    let s := step b t q x
    Valid b t s ∧ Clear t s (w ++ [x]) ∧ (w ++ [x]).length = s.d*b+s.i := by
  classical
  obtain ⟨count,avoids⟩ := markOK x ok fresh
  have less := ok.phase
  have dep := ok.depth
  dsimp only [step]
  split
  · rename_i h
    exact ⟨⟨dep,h,ok.count,ok.size,ok.fits,inter_subset_right,count⟩,
      avoids, by simp [clock,Nat.add_assoc]⟩
  · rename_i h
    have last : q.i+1=b := by omega
    have before : q.d < t := by
      by_contra fail
      rw [show t=q.d by omega,Nat.succ_mul] at room
      omega
    let A := chooseNext b q.d q.A (mark t q x)
    have hr : A ⊆ children q.A \ mark t q x ∧ A.card = b ∧
        nodes (q.d+1) A ≤ 2*b+(q.d+1) := by
      have cond : q.A.card = b ∧ nodes q.d q.A ≤ 2*b+q.d ∧ (mark t q x).card ≤ b :=
        ⟨ok.count,ok.size,by omega⟩
      dsimp only [A,chooseNext]
      rw [dif_pos cond]
      exact (thin _ _ _ _ cond.1 cond.2.1 cond.2.2).choose_spec
    have fit : Fits b (q.d+1) A := fun a ha => kidsFit ok.fits a (mem_sdiff.mp (hr.1 ha)).1
    refine ⟨⟨before,by dsimp; omega,hr.2.1,hr.2.2,fit,empty_subset _,le_rfl⟩,?_,?_⟩
    · intro y hy invalid
      have bad : y / 4^(t-(q.d+1+1)) ∈ cells t (q.d+1) A := (mem_sdiff.mp invalid).1
      apply avoids y hy
      rw [cells,if_pos before]
      apply hr.1
      unfold cells at bad
      split at bad
      · rename_i earlier
        have z := parentMem bad
        rw [Nat.div_div_eq_div_mul,← Nat.pow_succ,show (t-(q.d+1+1)).succ = t-(q.d+1) by omega] at z
        exact z
      · rename_i later
        rwa [show t-(q.d+1) = t-(q.d+1+1) by omega]
    · simp only [List.length_append,List.length_singleton,Nat.succ_mul]
      omega

theorem streamOK {b t : ℕ} (pos : 0 < b) (w : List ℕ) (room : w.length < (t+1)*b) :
    let q := w.foldl (step b t) (start b)
    Valid b t q ∧ Clear t q w ∧ w.length = q.d*b+q.i := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨startOK pos _, by simp [Clear], by simp [start]⟩
  | append_singleton w x ih =>
    simp only [List.length_append,List.length_singleton] at room
    obtain ⟨ok,old,c⟩ := ih (by omega)
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact stepOK x ok old c room

/-- Fixed-length masks for a given set of possible node positions. -/
def mask (S A : Finset ℕ) : List Bool := S.toList.map (fun x => decide (x ∈ A))

theorem maskCancel {S A B : Finset ℕ} {u v : List Bool} (a : A ⊆ S) (b : B ⊆ S)
    (e : mask S A ++ u = mask S B ++ v) : A = B ∧ u = v := by
  have eq := List.append_inj e (by simp [mask])
  refine ⟨?_,eq.2⟩
  have same := List.map_inj_left.mp eq.1
  ext x
  by_cases yes : x ∈ S
  · simpa using same x (mem_toList.mpr yes)
  · exact ⟨fun h => False.elim (yes (a h)),fun h => False.elim (yes (b h))⟩

def pack (b : ℕ) : ℕ → Finset ℕ → List Bool
  | 0, A => mask (range b) A
  | d+1, A => pack b d (parents A) ++ mask (children (parents A)) A

theorem parentFit {b d : ℕ} {A : Finset ℕ} (fit : Fits b (d+1) A) :
    Fits b d (parents A) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 4),Nat.mul_assoc,← Nat.pow_succ]
  exact fit _ hy

theorem within (A : Finset ℕ) : A ⊆ children (parents A) := by
  intro x hx
  have parent : x/4 ∈ parents A := mem_image.mpr ⟨x,hx,rfl⟩
  exact mem_image.mpr ⟨(x/4,⟨x%4,by omega⟩),mem_product.mpr ⟨parent,mem_univ _⟩,by dsimp; omega⟩

theorem packCancel {b d : ℕ} {A B : Finset ℕ} {u v : List Bool}
    (a : Fits b d A) (c : Fits b d B) (e : pack b d A ++ u = pack b d B ++ v) :
    A = B ∧ u = v := by
  induction d generalizing A B u v with
  | zero =>
    have h {T : Finset ℕ} (f : Fits b 0 T) : T ⊆ range b := by
      intro x hx
      exact mem_range.mpr (by simpa using f x hx)
    exact maskCancel (h a) (h c) e
  | succ d ih =>
    simp only [pack,List.append_assoc] at e
    obtain ⟨eq,last⟩ := ih (parentFit a) (parentFit c) e
    rw [eq] at last
    have sub := within A
    rw [eq] at sub
    exact maskCancel sub (within B) last

theorem packLength (b d : ℕ) (A : Finset ℕ) :
    (pack b d A).length + 4*A.card = b + 4*nodes d A := by
  induction d generalizing A with
  | zero => simp [pack,mask,nodes]
  | succ d ih =>
    have rec' := ih (parents A)
    simp only [pack,List.length_append,mask,List.length_map,length_toList,childCount,nodes]
    omega

def unary (d : ℕ) := List.replicate d true ++ [false]

theorem unaryCancel {i j : ℕ} {u v : List Bool}
    (e : unary i ++ u = unary j ++ v) : i = j ∧ u = v := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨rfl,by simpa [unary] using e⟩
    | succ j => simp [unary,List.replicate_succ] at e
  | succ i ih =>
    cases j with
    | zero => simp [unary,List.replicate_succ] at e
    | succ j =>
      have h : unary i ++ u = unary j ++ v := by
        simpa [unary,List.replicate_succ] using e
      exact ⟨congrArg Nat.succ (ih h).1,(ih h).2⟩

def code (b t : ℕ) (q : State) :=
  unary q.d ++ (unary q.i ++ (pack b q.d q.A ++ mask (cells t q.d q.A) q.H))

theorem codeCancel {b t : ℕ} {q s : State} {u v : List Bool}
    (hq : Valid b t q) (hs : Valid b t s) (e : code b t q ++ u = code b t s ++ v) :
    q = s := by
  rcases q with ⟨d,i,A,H⟩
  rcases s with ⟨j,k,B,G⟩
  simp only [code,List.append_assoc] at e
  obtain ⟨rfl,rest⟩ := unaryCancel e
  obtain ⟨rfl,body⟩ := unaryCancel rest
  obtain ⟨rfl,tail⟩ := packCancel hq.fits hs.fits body
  have same : H = G := (maskCancel hq.inside hs.inside tail).1
  rw [same]

def width (b t : ℕ) := 10*b + 5*t + 2

theorem codeLength {b t : ℕ} {q : State} (h : Valid b t q) :
    (code b t q).length ≤ width b t := by
  have sz := h.size
  have le := h.depth
  have short := h.phase
  have count := h.count
  have len := packLength b q.d q.A
  have hc : (cells t q.d q.A).card ≤ 4*b := by
    unfold cells
    split
    · rw [childCount]
      omega
    · omega
  simp only [code,unary,List.length_append,List.length_replicate,List.length_cons,
    List.length_nil,mask,List.length_map,length_toList,width]
  omega

def bits (n : ℕ) (s : List Bool) : Fin n → Bool :=
  if eq : s.length = n then fun i => s.get (Fin.cast eq.symm i) else fun _ => false

theorem bitsGet (n : ℕ) (s : List Bool) (h : s.length = n) :
    List.ofFn (bits n s) = s := by
  subst n
  simp [bits]

def enc (b t : ℕ) (q : State) : Fin (width b t) → Bool :=
  let s := code b t q
  bits (width b t) (s ++ List.replicate (width b t - s.length) false)

theorem encGet {b t : ℕ} {q : State} (h : Valid b t q) :
    List.ofFn (enc b t q) =
      code b t q ++ List.replicate (width b t - (code b t q).length) false := by
  apply bitsGet
  rw [List.length_append,List.length_replicate]
  have c := codeLength h
  omega

def dec (b t : ℕ) (v : Fin (width b t) → Bool) : State := by
  classical
  exact if e : ∃ q, Valid b t q ∧ enc b t q = v then e.choose else start b

theorem decEnc {b t : ℕ} {q : State} (h : Valid b t q) :
    dec b t (enc b t q) = q := by
  classical
  have e : ∃ s, Valid b t s ∧ enc b t s = enc b t q := ⟨q,h,rfl⟩
  rw [dec,dif_pos e]
  obtain ⟨valid,same⟩ := e.choose_spec
  have eq := congrArg List.ofFn same
  rw [encGet valid,encGet h] at eq
  exact codeCancel valid h eq

def change (b t : ℕ) (v : Fin (width b t) → Bool) (x : ℕ) :=
  enc b t (step b t (dec b t v) x)

theorem encRun {b t : ℕ} (pos : 0 < b) (w : List ℕ)
    (room : w.length < (t+1)*b) :
    w.foldl (change b t) (enc b t (start b)) = enc b t (w.foldl (step b t) (start b)) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w x ih =>
    simp only [List.length_append,List.length_singleton] at room
    have old : w.length < (t+1)*b := by omega
    have valid := (streamOK pos w old).1
    rw [List.foldl_append,List.foldl_append,ih old]
    simp only [List.foldl_cons,List.foldl_nil,change,decEnc valid]

/-- The only persistent information in this streaming model is a fixed
    vector of n bits. The input may even be a natural outside the alphabet. -/
def Solves (m r n : ℕ) : Prop :=
  ∃ (init : Fin n → Bool) (update : (Fin n → Bool) → ℕ → (Fin n → Bool))
    (out : (Fin n → Bool) → ℕ), ∀ w : List ℕ, w.length ≤ r →
      out (w.foldl update init) < m ∧ out (w.foldl update init) ∉ w

theorem machine {m r b t : ℕ} (pos : 0 < b)
    (enough : r < (t+1)*b) (fits : b*4^t ≤ m) :
    Solves m r (width b t) := by
  refine ⟨enc b t (start b),change b t,fun v => answer b t (dec b t v),?_⟩
  intro w hw
  have room := lt_of_le_of_lt hw enough
  obtain ⟨ok,fresh,_⟩ := streamOK pos w room
  simp only [encRun pos w room,decEnc ok]
  have h := answerOK ok fresh
  exact ⟨lt_of_lt_of_le h.1 fits,h.2⟩

/-- Concrete bound with integer arithmetic and no hidden asymptotic constants.
    Depth zero uses the last partial phase as a bitmap. -/
theorem optimalUpper (m r : ℕ) (hr : 0 < r) (hm : r < m) :
    ∃ n, Solves m r n ∧
      n ≤ 15*r.sqrt + 10*(r/(Nat.log 4 (m/r) + 1)) + 12 := by
  let t := min r.sqrt (Nat.log 4 (m/r))
  let b := r/(t+1) + 1
  have depth : t ≤ r.sqrt := min_le_left _ _
  have lv : t ≤ Nat.log 4 (m/r) := min_le_right _ _
  have pos : 0 < b := Nat.succ_pos _
  have enough : r < (t+1)*b := by
    rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul (by omega : 0 < t+1)]
    exact Nat.lt_succ_self _
  have small : b * 4^t ≤ m := by
    by_cases h : t = 0
    · simp [b,h]
      omega
    have smallb : b ≤ r := by
      have mul := Nat.mul_div_le r (t+1)
      have ge := Nat.mul_le_mul_right (r/(t+1)) (show 2 ≤ t+1 by omega)
      dsimp only [b]
      omega
    have cap : 4^t ≤ m/r := le_trans (Nat.pow_le_pow_right (by decide : 0 < 4) lv)
      (Nat.pow_log_le_self _ (Nat.div_pos hm.le hr).ne')
    exact le_trans (Nat.mul_le_mul smallb cap) (Nat.mul_div_le m r)
  refine ⟨width b t,machine pos enough small,?_⟩
  have split : t = r.sqrt ∨ t = Nat.log 4 (m/r) := min_choice _ _
  have bound : b ≤ r.sqrt + r/(Nat.log 4 (m/r)+1) + 1 := by
    dsimp only [b]
    rcases split with eq|eq
    · rw [eq]
      have s : r/(r.sqrt+1) < r.sqrt+1 := (Nat.div_lt_iff_lt_mul (by omega)).2
        (Nat.lt_succ_sqrt r)
      exact Nat.add_le_add_right (Nat.le_trans (Nat.le_of_lt_succ s) (Nat.le_add_right _ _)) 1
    · rw [eq]
      exact Nat.add_le_add_right (Nat.le_add_left _ _) 1
  unfold width
  omega

end


section Lower
variable {Q : Type} [Fintype Q]

/-- Enumerate words including arbitrary repetitions. -/
def words (U : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n+1 => (U ×ˢ words U n).image (fun p => p.1 :: p.2)

theorem wordCount (U : Finset ℕ) (n : ℕ) : (words U n).card = U.card^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,card_image_of_injective,card_product,ih,pow_succ,Nat.mul_comm]
    rintro ⟨x,u⟩ ⟨y,v⟩ h
    exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2

theorem wordMem {U : Finset ℕ} {n : ℕ} {w : List ℕ} :
    w ∈ words U n ↔ w.length = n ∧ ∀ x ∈ w, x ∈ U := by
  induction n generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons a w =>
      simp only [words,mem_image,Prod.exists,mem_product,List.cons.injEq]
      constructor
      · rintro ⟨x,v,⟨hx,hv⟩,rfl,rfl⟩
        obtain ⟨l,hs⟩ := ih.mp hv
        exact ⟨by simp [l],by simpa using And.intro hx hs⟩
      · rintro ⟨l,hs⟩
        refine ⟨a,w,⟨hs _ (List.mem_cons_self _ _),ih.mpr ⟨by simpa using l,?_⟩⟩,rfl,rfl⟩
        exact fun x hx => hs x (List.mem_cons_of_mem _ hx)

theorem coverSize {α : Type} [DecidableEq α] (A : Finset α) (F : α → Finset (List ℕ))
    (z : ℕ) (bound : ∀ a ∈ A, (F a).card ≤ z) : (A.biUnion F).card ≤ A.card*z := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    rw [biUnion_insert,card_insert_of_not_mem hx,Nat.succ_mul]
    have part := ih (fun a ha => bound _ (mem_insert_of_mem ha))
    have single := bound x (mem_insert_self _ _)
    exact (card_union_le _ _).trans (by omega)

variable (m : ℕ) (δ : Q → ℕ → Q) (f : Q → ℕ)

def live (q : Q) (s : ℕ) := (words (range m) s).image (fun v => f (v.foldl δ q))

def Good (q : Q) (s : ℕ) := ∀ v ∈ words (range m) s, f (v.foldl δ q) < m ∧ f (v.foldl δ q) ∉ v

omit [Fintype Q] in
theorem liveSub {q : Q} {s : ℕ} (g : Good m δ f q s) :
    live m δ f q s ⊆ range m := by
  intro y hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  exact mem_range.mpr (g v hv).1

omit [Fintype Q] in
theorem survive {q : Q} {s : ℕ} (hm : 0 < m) (g : Good m δ f q s) :
    s+1 ≤ (live m δ f q s).card := by
  let U := live m δ f q s
  by_contra bad
  let v := U.toList ++ List.replicate (s-U.card) 0
  have hv : v ∈ words (range m) s := by
    apply wordMem.mpr
    constructor
    · simp only [v,List.length_append,length_toList,List.length_replicate]
      change ¬ s+1 ≤ U.card at bad
      omega
    · intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact liveSub _ _ _ g (mem_toList.mp h)
      · rw [(List.mem_replicate.mp h).2]
        exact mem_range.mpr hm
  have hin : f (v.foldl δ q) ∈ U := mem_image.mpr ⟨v,hv,rfl⟩
  exact (g v hv).2 (List.mem_append_left _ (mem_toList.mpr hin))

omit [Fintype Q] in
theorem descend {q : Q} {s a : ℕ} (g : Good m δ f q (s+a))
    (v : List ℕ) (hv : v ∈ words (live m δ f q (s+a)) a) :
    Good m δ f (v.foldl δ q) s ∧ live m δ f (v.foldl δ q) s ⊆ live m δ f q (s+a) ∧
    ∀ x ∈ v, x ∉ live m δ f (v.foldl δ q) s := by
  have join (w : List ℕ) (hw : w ∈ words (range m) s) :
      v ++ w ∈ words (range m) (s+a) := by
    obtain ⟨lv,sv⟩ := wordMem.mp hv
    obtain ⟨lw,sw⟩ := wordMem.mp hw
    refine wordMem.mpr ⟨by simp [lv,lw,Nat.add_comm],?_⟩
    intro x hx
    exact (List.mem_append.mp hx).elim (fun h => liveSub _ _ _ g (sv x h)) (sw x)
  constructor
  · intro w hw
    have r := g _ (join w hw)
    rw [List.foldl_append] at r
    exact ⟨r.1, fun h => r.2 (List.mem_append_right _ h)⟩
  constructor
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨v++w, join w hw, congrArg f (List.foldl_append _ _ _ _)⟩
  · intro x hx h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    have r := g _ (join w hw)
    rw [List.foldl_append] at r
    exact r.2 (List.mem_append_left _ hx)

theorem half {q : Q} {n s : ℕ} (hm : 0 < m)
    (cap : Fintype.card Q ≤ 2^n) (g : Good m δ f q (s+(n+1))) :
    ∃ p, Good m δ f p s ∧ 2*(live m δ f p s).card ≤ (live m δ f q (s+(n+1))).card := by
  classical
  let U := live m δ f q (s+(n+1))
  let V (p : Q) := live m δ f p s
  let A := (univ : Finset Q).filter (fun p => U.card < 2*(U ∩ V p).card)
  let F (p : Q) := words (U \ V p) (n+1)
  have small (p : Q) (hp : p ∈ A) : (F p).card ≤ (U.card/2)^(n+1) := by
    have big := (mem_filter.mp hp).2
    have parts := card_sdiff_add_card_inter U (V p)
    dsimp only [F]
    rw [wordCount]
    exact Nat.pow_le_pow_left (by omega) _
  have few : A.card ≤ 2^n := by
    have h := card_le_card (show A ⊆ univ from subset_univ _)
    rw [card_univ] at h
    exact h.trans cap
  by_contra no
  have covered : words U (n+1) ⊆ A.biUnion F := by
    intro v hv
    obtain ⟨good,sub,miss⟩ := descend _ _ _ g v hv
    let p := v.foldl δ q
    have big : U.card < 2*(V p).card :=
      Nat.lt_of_not_ge (fun h => no ⟨p,good,h⟩)
    refine mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rwa [inter_eq_right.mpr (show V p ⊆ U from sub)]
    · obtain ⟨len,inside⟩ := wordMem.mp hv
      exact wordMem.mpr ⟨len,fun x hx => mem_sdiff.mpr ⟨inside x hx,miss x hx⟩⟩
  have bound := (card_le_card covered).trans ((coverSize _ _ _ small).trans (Nat.mul_le_mul_right _ few))
  rw [wordCount] at bound
  have halfpos : 0 < U.card / 2 := by
    have enough : s+(n+1)+1 ≤ U.card := survive _ _ _ hm g
    omega
  have lower : 2^n * (U.card/2)^(n+1) < U.card^(n+1) := by
    have prod := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right
      (by decide : 1 < 2) (Nat.lt_succ_self n)) (Nat.pow_pos (n:=n+1) halfpos)
    rw [← Nat.mul_pow] at prod
    exact lt_of_lt_of_le prod (Nat.pow_le_pow_left (by omega) _)
  exact Nat.not_lt_of_ge bound lower

theorem iterated {q : Q} {n s : ℕ} (hm : 0 < m) (cap : Fintype.card Q ≤ 2^n)
    (a : ℕ) (g : Good m δ f q (s+a*(n+1))) :
    2^a*(s+1) ≤ (live m δ f q (s+a*(n+1))).card := by
  induction a generalizing q with
  | zero => simpa using survive m δ f hm g
  | succ a ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at g ⊢
    obtain ⟨p,hp,le⟩ := half _ _ _ hm cap g
    rw [Nat.pow_succ,Nat.mul_comm (2^a),Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_left _ (ih hp)) le

/-- At a fixed final time, every continuation over [m] must be answered
    correctly. There is no requirement on prefixes. -/
theorem lowerPacking {q : Q} {n r : ℕ} (hm : 0 < m) (cap : Fintype.card Q ≤ 2^n)
    (g : Good m δ f q r) (a : ℕ) (ha : a*(n+1) ≤ r) :
    2^a * (r-a*(n+1)+1) ≤ min m (2^n) := by
  have sub : (live m δ f q r).card ≤ m := by
    simpa using card_le_card (liveSub m δ f g)
  have out : live m δ f q r ⊆ univ.image f := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
  have many := iterated m δ f (q:=q) (s:=r-a*(n+1)) hm cap a
    (by rwa [Nat.sub_add_cancel ha])
  rw [Nat.sub_add_cancel ha] at many
  have few := (card_le_card out).trans card_image_le
  rw [card_univ] at few
  exact many.trans (le_min sub (few.trans cap))

theorem lower {q : Q} {n r : ℕ} (hr : 0 < r) (hm : r < m)
    (cap : Fintype.card Q ≤ 2^n) (g : Good m δ f q r) :
    r.sqrt ≤ n ∧ r/(Nat.log 4 (m/r)+1) ≤ 6*(n+1) := by
  have pos := Nat.lt_trans hr hm
  constructor
  · apply Nat.le_of_lt_succ
    rw [Nat.sqrt_lt]
    by_contra falsehood
    have h := lowerPacking _ _ _ pos cap g (n+1) (Nat.le_of_not_lt falsehood)
    have p := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self n)
    have mult := Nat.mul_le_mul_left (2^(n+1)) (show 1 ≤ r-(n+1)*(n+1)+1 by omega)
    rw [Nat.mul_one] at mult
    omega
  · let l := Nat.log 4 (m/r)+1
    let a := 2*l+1
    have smaller : m < 4^l*r := Nat.lt_mul_of_div_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 4) _) hr
    have short : r < 2*(a*(n+1)) := by
      by_contra fail
      have part := lowerPacking _ _ _ pos cap g a (by omega)
      have mult := Nat.mul_le_mul_left (4^l) (show r ≤ 2*(r-a*(n+1)+1) by omega)
      have eq : 2^a = 4^l * 2 := by
        dsimp only [a]
        rw [Nat.pow_succ,Nat.pow_mul]
      rw [eq,Nat.mul_assoc] at part
      omega
    have len : a ≤ 3*l := by dsimp only [a,l]; omega
    have larger := Nat.mul_le_mul_right (n+1) len
    have sufficient : r < 6*(n+1)*l := by
      rw [Nat.mul_comm 6,Nat.mul_assoc,Nat.mul_comm (n+1)]
      rw [show 6*l = 2*(3*l) by omega,Nat.mul_assoc 2]
      omega
    exact le_of_lt ((Nat.div_lt_iff_lt_mul (show 0 < l by dsimp [l]; omega)).mpr sufficient)


/-- Within a constant factor of every fixed-horizon deterministic machine.
    The produced machine answers every prefix using an encoded bit vector. -/
theorem competitive {q : Q} {n r : ℕ} (hr : 0 < r) (hm : r < m)
    (cap : Fintype.card Q ≤ 2^n) (g : Good m δ f q r) :
    ∃ B, Solves m r B ∧ B ≤ 147*n := by
  obtain ⟨B,ok,size⟩ := optimalUpper m r hr hm
  have bounds := lower m δ f hr hm cap g
  have positive : 0 < r.sqrt := by
    have h := Nat.lt_succ_sqrt r
    by_contra no
    rw [show r.sqrt = 0 by omega] at h
    omega
  exact ⟨B,ok,by omega⟩

end Lower

end MissingItems

namespace MissingItems.Regions

/-- Number of regions, each supporting t² arrivals including repetitions. -/
def count (r t : ℕ) := (r-1)/(t*t)+1

theorem packing {m r t : ℕ} (pos : 0 < t) (sq : t*t ≤ r) (room : r*4^t ≤ m) :
    r ≤ count r t * (t*t) ∧ count r t * t ≤ r/t+t ∧
    count r t * t ≤ r ∧ count r t * (t*4^t) ≤ m := by
  let d := (r-1)/(t*t)
  have h : d*(t*t) ≤ r-1 := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le _ _
  have gt : d*t ≤ r/t := by
    rw [Nat.le_div_iff_mul_le pos,Nat.mul_assoc]
    omega
  have dc : count r t = d+1 := rfl
  have upper : count r t*t ≤ r := by
    by_cases one : t = 1
    · subst t
      simp [count]
      omega
    have two : 2 ≤ t := by omega
    have a : t*2 ≤ r := (Nat.mul_le_mul_left t two).trans sq
    have b : d*t*2 ≤ r :=
      (Nat.mul_le_mul_left (d*t) two).trans (by rw [Nat.mul_assoc]; omega)
    rw [dc,Nat.succ_mul]
    omega
  refine ⟨?_,?_,upper,?_⟩
  · have lt := Nat.lt_mul_of_div_lt
      (show (r-1)/(t*t) < count r t from Nat.lt_succ_self _) (Nat.mul_pos pos pos)
    omega
  · rw [dc,Nat.succ_mul]
    omega
  · rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ upper).trans room

def project (z i : ℕ) (w : List ℕ) :=
  (w.filter (fun x => decide (x/z = i))).map (fun x => x%z)

def below (z i : ℕ) (w : List ℕ) := (w.filter (fun x => decide (x/z < i))).length

theorem split (z i : ℕ) (w : List ℕ) :
    below z (i+1) w = below z i w + (project z i w).length := by
  unfold below project
  rw [List.length_map]
  induction w with
  | nil => rfl
  | cons a w ih =>
    rcases Nat.lt_trichotomy (a/z) i with h|h|h
    · simp [Nat.lt_succ_of_lt h,h,Nat.ne_of_lt h,ih]
      omega
    · simp [h,ih]
      omega
    · simp [Nat.not_lt.mpr h,Nat.not_lt.mpr (Nat.le_of_lt h),Nat.ne_of_gt h,ih]

theorem available {z c g : ℕ} (pos : 0 < g) (w : List ℕ) (length : w.length ≤ g*c) :
    ∃ i : Fin g, (project z i.val w).length ≤ c := by
  by_contra bad
  have lb (n) (hn : n ≤ g) : n*(c+1) ≤ below z n w := by
    induction n with
    | zero => simp
    | succ n ih =>
      have big : c < (project z n w).length :=
        Nat.lt_of_not_ge (fun e => bad ⟨⟨n,hn⟩,e⟩)
      rw [Nat.succ_mul,split]
      exact Nat.add_le_add (ih (by omega)) big
  have total := (lb g (le_refl _)).trans (List.length_filter_le _ _)
  rw [Nat.mul_succ] at total
  omega

/-- The count c+1 denotes retirement. States at retired indices are never read. -/
abbrev Bank (Q : Type) (c g : ℕ) := Fin g → Fin (c+2) × Q

variable {Q : Type} {g c z : ℕ}

def init (q : Q) : Bank Q c g := fun _ => (⟨0,by omega⟩,q)

def step (z : ℕ) (δ : Q → ℕ → Q) (b : Bank Q c g) (x : ℕ) : Bank Q c g :=
  fun i => if h : x/z = i.val ∧ (b i).1.val ≤ c then
    (⟨(b i).1.val+1, by have := h.2; omega⟩,δ (b i).2 (x%z))
  else b i

theorem tracked (δ : Q → ℕ → Q) (q : Q) (w : List ℕ) (i : Fin g) :
    let a := (w.foldl (step z δ) (init q : Bank Q c g)) i
    let v := project z i.val w
    a.1.val = min v.length (c+1) ∧ (v.length ≤ c → a.2 = v.foldl δ q) := by
  induction w using List.reverseRecOn with
  | nil => simp [init,project]
  | append_singleton w x ih =>
    let b := w.foldl (step z δ) (init q : Bank Q c g)
    let v := project z i.val w
    have ctr : (b i).1.val = min v.length (c+1) := ih.1
    have sim : v.length ≤ c → (b i).2 = v.foldl δ q := ih.2
    rw [List.foldl_append]
    by_cases h : x/z = i.val
    · have ext : project z i.val (w ++ [x]) = v ++ [x%z] := by
        simp [project,v,List.filter_append,h]
      simp only [ext,List.length_append,List.length_singleton,List.foldl_append,
        List.foldl_cons,List.foldl_nil]
      change ((step z δ b x i).1.val = _ ∧ (_ → (step z δ b x i).2 = _))
      by_cases ok : v.length ≤ c
      · have can : (b i).1.val ≤ c := by omega
        simp [step,h,can,sim ok]
        omega
      · have cant : ¬ (b i).1.val ≤ c := by omega
        simp [step,h,cant]
        omega
    · have ext : project z i.val (w ++ [x]) = v := by simp [project,v,List.filter_append,h]
      simp only [ext,List.foldl_cons,List.foldl_nil]
      change ((step z δ b x i).1.val = _ ∧ (_ → (step z δ b x i).2 = _))
      simpa [step,h] using And.intro ctr sim

/-- Any unretired region yields a global answer. The stream may contain
    arbitrary naturals outside the addressed segment. -/
theorem lift {m : ℕ} (gp : 0 < g) (zp : 0 < z) (fits : g*z ≤ m)
    (δ : Q → ℕ → Q) (q : Q) (f : Q → ℕ)
    (localOK : ∀ v : List ℕ, v.length ≤ c → f (v.foldl δ q) < z ∧ f (v.foldl δ q) ∉ v)
    (w : List ℕ) (room : w.length ≤ g*c) :
    let b := w.foldl (step z δ) (init q : Bank Q c g)
    (∃ i, (b i).1.val ≤ c) ∧ ∀ i, (b i).1.val ≤ c →
      z*i.val + f (b i).2 < m ∧ z*i.val + f (b i).2 ∉ w := by
  let b := w.foldl (step z δ) (init q : Bank Q c g)
  constructor
  · obtain ⟨i,hi⟩ := available (z:=z) gp w room
    refine ⟨i,?_⟩
    rw [(tracked (z:=z) (c:=c) δ q w i).1]
    exact (min_le_left _ _).trans hi
  · intro i hi
    have a := tracked (z:=z) (c:=c) δ q w i
    rw [a.1] at hi
    have small : (project z i.val w).length ≤ c := by omega
    let y := f (b i).2
    have good : y < z ∧ y ∉ project z i.val w := by
      dsimp only [y,b]
      rw [a.2 small]
      exact localOK _ small
    change z*i.val + y < m ∧ z*i.val + y ∉ w
    constructor
    · have upper := Nat.mul_le_mul_left z (show i.val+1 ≤ g from i.isLt)
      rw [Nat.mul_succ,Nat.mul_comm z g] at upper
      omega
    · intro hit
      apply good.2
      apply List.mem_map.mpr
      refine ⟨z*i.val+y,List.mem_filter.mpr ⟨hit,?_⟩,?_⟩
      · simp [Nat.mul_add_div zp,Nat.div_eq_of_lt good.1]
      · simp [Nat.mul_add_mod,Nat.mod_eq_of_lt good.1]

/-- Instantiate the live-region construction with encoded local forests. -/
theorem regional {m r t : ℕ} (pos : 0 < t) (sq : t*t ≤ r) (room : r*4^t ≤ m) :
    let Q := Fin (width t t) → Bool
    let z := t*4^t
    let B := Bank Q (t*t) (count r t)
    ∃ (q : Q) (δ : Q → ℕ → Q) (f : Q → ℕ), ∀ w : List ℕ, w.length ≤ r →
      let b := w.foldl (step z δ) (init q : B)
      (∃ i, (b i).1.val ≤ t*t) ∧ ∀ i, (b i).1.val ≤ t*t →
        z*i.val + f (b i).2 < m ∧ z*i.val + f (b i).2 ∉ w := by
  have bounds := packing pos sq room
  have enough : t*t < (t+1)*t := by rw [Nat.succ_mul]; omega
  obtain ⟨q,δ,f,ok⟩ := machine (b:=t) (t:=t) pos enough (le_refl (t*4^t))
  have zp := Nat.mul_pos pos (Nat.pow_pos (by decide : 0 < 4) (n:=t))
  exact ⟨q,δ,f,fun w len => lift (Nat.succ_pos _) zp bounds.2.2.2 δ q f ok w
    (len.trans bounds.1)⟩

end MissingItems.Regions

namespace MissingItems.Regions
open Finset ReplayedGates
noncomputable section

/-- One leftmost leaf under each available cell. -/
def offers (t : ℕ) (q : State) : Finset ℕ :=
  (cells t q.d q.A \ q.H).image (fun y => y * 4^(t-(q.d+1)))

theorem offersOK {b t : ℕ} {q : State} {w : List ℕ}
    (ok : Valid b t q) (fresh : Clear t q w) (len : q.d*b+q.i ≤ t*b) :
    b ≤ (offers t q).card ∧ ∀ y ∈ offers t q, y < b*4^t ∧ y ∉ w := by
  have pos : 0 < 4^(t-(q.d+1)) := Nat.pow_pos (by decide)
  have fact : b + q.H.card ≤ (cells t q.d q.A).card ∧
      Fits b (min t (q.d+1)) (cells t q.d q.A) := by
    have hi := ok.few
    unfold cells
    split
    · rename_i h
      have small := ok.phase
      rw [min_eq_right h,childCount,ok.count]
      exact ⟨by omega,kidsFit ok.fits⟩
    · have dep : q.d = t := by have := ok.depth; omega
      rw [dep] at len
      rw [dep,min_eq_left (by omega),ok.count]
      exact ⟨by omega,dep ▸ ok.fits⟩
  constructor
  · unfold offers
    rw [card_image_of_injective _ (fun _ _ h => Nat.mul_right_cancel pos h)]
    have := le_card_sdiff q.H (cells t q.d q.A)
    omega
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    constructor
    · have bound := Nat.mul_lt_mul_of_pos_right (fact.2 x (mem_sdiff.mp hx).1) pos
      rwa [Nat.mul_assoc b, ← Nat.pow_add,show min t (q.d+1) + (t-(q.d+1)) = t by omega] at bound
    · intro mem
      have no := fresh _ mem
      rw [Nat.mul_div_cancel _ pos] at no
      exact no hx

abbrev Bits (t : ℕ) := Fin (width t t) → Bool

def offered (t : ℕ) (v : Bits t) := offers t (dec t t v)

theorem offeredOK {t : ℕ} (pos : 0 < t) (v : List ℕ) (small : v.length ≤ t*t) :
    let ys := offered t (v.foldl (change t t) (enc t t (start t)))
    t ≤ ys.card ∧ ∀ y ∈ ys, y < t*4^t ∧ y ∉ v := by
  have room : v.length < (t+1)*t := by rw [Nat.succ_mul]; omega
  obtain ⟨ok,fresh,c⟩ := streamOK pos v room
  simp only [offered,encRun pos v room,decEnc ok]
  exact offersOK ok fresh (c ▸ small)

variable {t g : ℕ}

abbrev Store (t g : ℕ) := Bank (Bits t) (t*t) g

def atRegion (b : Store t g) (i : ℕ) : Finset ℕ :=
  if hi : i < g then
    let a := b ⟨i,hi⟩
    if a.1.val ≤ t*t then (offered t a.2).image (fun y => t*4^t*i+y) else ∅
  else ∅

def pool (b : Store t g) : ℕ → Finset ℕ
  | 0 => ∅
  | i+1 => pool b i ∪ atRegion b i

def process (t g : ℕ) (v : List ℕ) : Store t g :=
  v.foldl (step (t*4^t) (change t t)) (init (enc t t (start t)))

/-- At each position either its arrivals pay for its retirement, or
    at least t clean leaves remain available there. -/
theorem regionOK (pos : 0 < t) (v : List ℕ) {i : ℕ} (hi : i < g) :
    let z := t*4^t
    let s := atRegion (process t g v) i
    t*t ≤ (project z i v).length + s.card*t ∧
      ∀ y ∈ s, z*i ≤ y ∧ y < z*(i+1) ∧ y ∉ v := by
  let z := t*4^t
  have zp : 0 < z := Nat.mul_pos pos (Nat.pow_pos (by decide))
  let a := process t g v ⟨i,hi⟩
  let u := project z i v
  have sim : a.1.val = min u.length (t*t+1) ∧
      (u.length ≤ t*t → a.2 = u.foldl (change t t) (enc t t (start t))) :=
    tracked (z:=z) (c:=t*t) (change t t) (enc t t (start t)) v (⟨i,hi⟩ : Fin g)
  simp only [atRegion,dif_pos hi]
  change (t*t ≤ u.length + (if a.1.val ≤ t*t then
    (offered t a.2).image (fun y => z*i+y) else ∅).card*t ∧ _)
  by_cases h : u.length ≤ t*t
  · have live : a.1.val ≤ t*t := by omega
    change (process t g v ⟨i,hi⟩).1.val ≤ t*t at live
    have state := sim.2 h
    change (process t g v ⟨i,hi⟩).2 = _ at state
    simp only [a,if_pos live,state]
    obtain ⟨many,good⟩ := offeredOK pos u h
    constructor
    · rw [card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]
      exact (Nat.mul_le_mul_right t many).trans (Nat.le_add_left _ _)
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨lt,no⟩ := good x hx
      refine ⟨Nat.le_add_right _ _, by rw [Nat.mul_succ]; exact Nat.add_lt_add_left lt _, ?_⟩
      intro hit
      apply no
      apply List.mem_map.mpr
      refine ⟨z*i+x,List.mem_filter.mpr ⟨hit,?_⟩,?_⟩
      · change x < z at lt
        simp [Nat.mul_add_div zp,Nat.div_eq_of_lt lt]
      · change x < z at lt
        simp [Nat.mul_add_mod,Nat.mod_eq_of_lt lt]
  · have dead : ¬ (process t g v ⟨i,hi⟩).1.val ≤ t*t := by change ¬ a.1.val ≤ _; omega
    simp [a,dead]
    omega

theorem poolOK (pos : 0 < t) (v : List ℕ) {j : ℕ} (hj : j ≤ g) :
    let z := t*4^t
    let s := pool (process t g v) j
    j*(t*t) ≤ below z j v + s.card*t ∧ ∀ y ∈ s, y < z*j ∧ y ∉ v := by
  induction j with
  | zero => simp [pool]
  | succ i ih =>
    obtain ⟨earlier,left⟩ := ih (by omega)
    obtain ⟨next,right⟩ := regionOK pos v (i:=i) (g:=g) hj
    have dis : Disjoint (pool (process t g v) i) (atRegion (process t g v) i) := by
      apply disjoint_left.mpr
      intro y hy hit
      exact Nat.not_le.mpr (left y hy).1 (right y hit).1
    simp only [pool,card_union_of_disjoint dis, Nat.succ_mul i,split,Nat.add_mul]
    constructor
    · omega
    · intro y hy
      rcases mem_union.mp hy with a|a
      · exact ⟨lt_of_lt_of_le (left y a).1 (Nat.mul_le_mul_left _ (Nat.le_succ _)), (left y a).2⟩
      · exact (right y a).2

/-- Doubling the region count leaves at least n*t distinct unhit
    leaves after every prefix, even when local traffic is unbalanced. -/
theorem supply {n : ℕ} (pos : 0 < t) (v : List ℕ) (room : v.length ≤ n*(t*t)) :
    let s := pool (process t (2*n) v) (2*n)
    n*t ≤ s.card ∧ ∀ y ∈ s, y < t*4^t*(2*n) ∧ y ∉ v := by
  obtain ⟨bound,good⟩ := poolOK pos v (le_refl (2*n))
  refine ⟨Nat.le_of_mul_le_mul_right ?_ pos,good⟩
  have small : below (t*4^t) (2*n) v ≤ n*(t*t) :=
    (List.length_filter_le _ _).trans room
  rw [Nat.mul_assoc 2] at bound
  rw [Nat.mul_assoc n]
  omega

def expand (a : ℕ) (s : Finset ℕ) :=
  (s ×ˢ range a).image (fun p => a*p.1+p.2)

theorem expandOK {a z m : ℕ} (pos : 0 < a) (fits : a*z ≤ m) (s : Finset ℕ)
    (w : List ℕ) (good : ∀ y ∈ s, y < z ∧ y ∉ w.map (fun x => x/a)) :
    (expand a s).card = s.card * a ∧ ∀ x ∈ expand a s, x < m ∧ x ∉ w := by
  have div (i j : ℕ) (h : j < a) : (a*i+j)/a = i := by
    simp [Nat.mul_add_div pos,Nat.div_eq_of_lt h]
  constructor
  · unfold expand
    rw [card_image_of_injOn,card_product,card_range]
    rintro ⟨i,j⟩ hij ⟨u,v⟩ huv eq
    have hj := mem_range.mp (mem_product.mp hij).2
    have hv := mem_range.mp (mem_product.mp huv).2
    change a*i+j = a*u+v at eq
    have same : i = u := (div i j hj).symm.trans (eq.symm ▸ div u v hv)
    subst u
    exact Prod.ext rfl (Nat.add_left_cancel eq)
  · intro x hx
    obtain ⟨⟨i,j⟩,p,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,hj⟩ := mem_product.mp p
    have lt : j < a := mem_range.mp hj
    obtain ⟨small,absent⟩ := good i hi
    constructor
    · have ub := (Nat.mul_le_mul_left a small).trans fits
      rw [Nat.mul_succ] at ub
      change a*i+j < m
      omega
    · intro bad
      exact absent (List.mem_map.mpr ⟨a*i+j,bad,div i j lt⟩)

def selectK (k : ℕ) (s : Finset ℕ) : Finset ℕ :=
  if h : k ≤ s.card then (powersetCard_nonempty.mpr h).choose else ∅

def groupSize (k b : ℕ) := (k-1)/b+1

theorem grouping {b k : ℕ} (bp : 0 < b) (kp : 0 < k) :
    k ≤ b*groupSize k b ∧ b*groupSize k b ≤ k+b := by
  have low := Nat.lt_mul_of_div_lt
    (show (k-1)/b < groupSize k b from Nat.lt_succ_self _) bp
  have high := Nat.mul_div_le (k-1) b
  rw [Nat.mul_comm (groupSize k b)] at low
  exact ⟨by omega, by unfold groupSize; rw [Nat.mul_succ]; omega⟩

/-- The sparse list machine. The choices of k elements and local decoders are
    finite maps. Enumerating the specific first clean groups is a RAM refinement. -/
theorem regionalLists {m r t k : ℕ} (pos : 0 < t) (sq : t*t ≤ r) (kp : 0 < k)
    (room : 2*(r+k)*4^t ≤ m) :
    let n := count r t
    let a := groupSize k (n*t)
    let q : Store t (2*n) := init (enc t t (start t))
    let update := fun b x => step (t*4^t) (change t t) b (x/a)
    let out := fun b => selectK k (expand a (pool (t:=t) (g:=2*n) b (2*n)))
    ∀ w : List ℕ, w.length ≤ r →
      let s := out (w.foldl update q)
      s.card = k ∧ ∀ x ∈ s, x < m ∧ x ∉ w := by
  let n := count r t
  let a := groupSize k (n*t)
  have single : r*4^t ≤ m := (Nat.mul_le_mul_right _ (show r ≤ 2*(r+k) by omega)).trans room
  obtain ⟨capacity,_,widthOK,_⟩ := packing pos sq single
  have bp : 0 < n*t := Nat.mul_pos (Nat.succ_pos _) pos
  have ap : 0 < a := Nat.succ_pos _
  obtain ⟨lo,hi⟩ := grouping bp kp
  have fits : a*(t*4^t*(2*n)) ≤ m := by
    have hi' : n*t*a ≤ r+k := by
      change n*t ≤ r at widthOK
      change n*t*a ≤ k+n*t at hi
      omega
    have eq : a*(t*4^t*(2*n)) = 2*(n*t*a)*4^t := by ac_rfl
    rw [eq]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hi')).trans room
  intro n' a' q update out w hw
  let v := w.map (fun x => x/a)
  have len : v.length ≤ n*(t*t) := by rw [List.length_map]; exact hw.trans capacity
  obtain ⟨many,good⟩ := supply pos v len
  let s := expand a (pool (process t (2*n) v) (2*n))
  obtain ⟨size,ok⟩ := expandOK ap fits _ w good
  have enough : k ≤ s.card := by
    change k ≤ n*t*a at lo
    exact (lo.trans (Nat.mul_le_mul_right a many)).trans_eq size.symm
  have sub : selectK k s ⊆ s ∧ (selectK k s).card = k := by
    rw [selectK,dif_pos enough]
    exact mem_powersetCard.mp (powersetCard_nonempty.mpr enough).choose_spec
  have works : (selectK k s).card = k ∧ ∀ x ∈ selectK k s, x < m ∧ x ∉ w :=
    ⟨sub.2,fun x hx => ok x (sub.1 hx)⟩
  simp only [s,process,v,List.foldl_map] at works
  exact works

end
end MissingItems.Regions

namespace MissingItems.Buckets
open Finset Regions
noncomputable section

def possible (g r : ℕ) :=
  (range g).powerset.filter fun s => s.card ≤ r

abbrev Config (g r : ℕ) := {s // s ∈ possible g r}

variable {g r : ℕ}

def initial (g r : ℕ) : Config g r := ⟨∅,by simp [possible]⟩

def add (a : ℕ) (s : Config g r) (x : ℕ) : Config g r :=
  if h : insert (x/a) s.val ∈ possible g r then ⟨_,h⟩ else s

def result (a k m : ℕ) (s : Config g r) :=
  selectK k (range m \ expand a s.val)

theorem summary {a m : ℕ} (ap : 0 < a) (cover : m ≤ g*a)
    (w : List ℕ) (len : w.length ≤ r) (valid : ∀ x ∈ w, x < m) :
    (w.foldl (add a) (initial g r)).val = w.toFinset.image (fun x => x/a) := by
  induction w using List.reverseRecOn with
  | nil => simp [initial]
  | append_singleton w x ih =>
    have h := ih (by simp at len; omega) (fun y hy => valid y (by simp [hy]))
    have good : (w ++ [x]).toFinset.image (fun y => y/a) ∈ possible g r := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr ?_,card_image_le.trans ((List.toFinset_card_le _).trans len)⟩
      intro i hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul ap).mpr
        (lt_of_lt_of_le (valid y (List.mem_toFinset.mp hy)) cover))
    have e : (w ++ [x]).toFinset.image (fun y => y/a) =
        insert (x/a) (w.foldl (add a) (initial g r)).val := by
      rw [h]
      ext y
      simp [List.toFinset_append,or_comm]
      rw [eq_comm]
    rw [e] at good
    rw [e,List.foldl_append,List.foldl_cons,List.foldl_nil]
    simp only [add,dif_pos good]

/-- All list sizes. The state is the subset of hit buckets, with at most r
    members. The result is determined even by the bucket support alone. -/
theorem bucketLists {m k : ℕ} (rp : 0 < r) (fit : r+k ≤ m) :
    let a := (m-k)/r
    let g := groupSize m a
    let run := fun w : List ℕ => w.foldl (add a) (initial g r)
    (∀ w : List ℕ, w.length ≤ r → (∀ x ∈ w, x < m) →
      (run w).val = w.toFinset.image (fun x => x/a) ∧
      (result a k m (run w)).card = k ∧ ∀ x ∈ result a k m (run w), x < m ∧ x ∉ w) ∧
    Fintype.card (Config g r) = (possible g r).card := by
  let a := (m-k)/r
  let g := groupSize m a
  have ap : 0 < a := Nat.div_pos (by omega) rp
  have cover : m ≤ g*a := by
    rw [Nat.mul_comm]
    exact (grouping ap (by omega : 0 < m)).1
  refine ⟨?_,Fintype.card_coe _⟩
  intro w len valid
  let q := w.foldl (add a) (initial g r)
  have eq : q.val = w.toFinset.image (fun x => x/a) := summary ap cover w len valid
  have size : (expand a q.val).card ≤ m-k := by
    apply card_image_le.trans
    rw [card_product,card_range]
    have small := (mem_filter.mp q.property).2
    exact (Nat.mul_le_mul_right a small).trans (Nat.mul_div_le (m-k) r)
  let s := range m \ expand a q.val
  have enough : k ≤ s.card := by
    have h := le_card_sdiff (expand a q.val) (range m)
    rw [card_range] at h
    change k ≤ (range m \ expand a q.val).card
    omega
  have sub : selectK k s ⊆ s ∧ (selectK k s).card = k := by
    rw [selectK,dif_pos enough]
    exact mem_powersetCard.mp (powersetCard_nonempty.mpr enough).choose_spec
  refine ⟨eq,sub.2,?_⟩
  intro x hx
  obtain ⟨inRange,clear⟩ := mem_sdiff.mp (sub.1 hx)
  refine ⟨mem_range.mp inRange,fun hit => clear ?_⟩
  apply mem_image.mpr
  refine ⟨(x/a,x%a),mem_product.mpr ⟨?_,mem_range.mpr (Nat.mod_lt x ap)⟩,Nat.div_add_mod x a⟩
  rw [eq]
  exact mem_image.mpr ⟨x,List.mem_toFinset.mpr hit,rfl⟩

end
end MissingItems.Buckets
