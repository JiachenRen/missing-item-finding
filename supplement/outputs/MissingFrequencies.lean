import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/- Order-invariant terminal search. Only the final answer is a function of counts. -/
namespace MissingItems.Frequency
open Finset
variable {X Q : Type} [Fintype X] [DecidableEq X]
abbrev Hist (X : Type) := X → ℕ
def mass (a : Hist X) := ∑ i, a i
def one (i : X) (n : ℕ) : Hist X := fun j => if i = j then n else 0
def hist (w : List X) : Hist X := fun i => w.count i
def ball (X : Type) [Fintype X] [DecidableEq X] (d : ℕ) :=
  (Fintype.piFinset fun _ : X => range (d+1)).filter fun u => mass u ≤ d

@[simp] theorem mass_one (x : X) (n : ℕ) : mass (one x n) = n :=
  Fintype.sum_ite_eq x (fun _ => n)

omit [DecidableEq X] in
@[simp] theorem mass_add (u v : Hist X) : mass (u+v) = mass u + mass v := by
  simp only [mass, Pi.add_apply, sum_add_distrib]

omit [DecidableEq X] in
theorem mass_mono {u v : Hist X} (le : ∀ i, u i ≤ v i) : mass u ≤ mass v :=
  sum_le_sum (fun i _ => le i)

omit [DecidableEq X] in
theorem coordinate (u : Hist X) (i : X) : u i ≤ mass u :=
  single_le_sum (f:=u) (fun _ _ => Nat.zero_le _) (mem_univ i)

@[simp] theorem ball_iff {u : Hist X} {d : ℕ} : u ∈ ball X d ↔ mass u ≤ d := by
  simp only [ball, mem_filter, Fintype.mem_piFinset, mem_range]
  exact ⟨And.right,fun h => ⟨fun i => Nat.lt_succ_of_le ((coordinate u i).trans h),h⟩⟩

def same (f : Hist X → X) (t : ℕ) (a b : Hist X) :=
  ∀ w, mass w ≤ t → f (a+w) = f (b+w)

/-- Some vector of degree t+1 cannot be shortened against tests of degree at most t. -/
theorem necessary (f : Hist X → X) (t : ℕ)
    (avoids : ∀ u, mass u ≤ 2*t+1 → u (f u) = 0) :
    ∃ c, mass c = t+1 ∧ ∀ b, same f t c b → t+1 ≤ mass b := by
  by_contra fail
  have shorten : ∀ u, mass u ≤ t+1 → ∃ b, mass b ≤ t ∧ same f t u b := by
    intro u hu
    by_cases h : mass u ≤ t
    · exact ⟨u,h,fun _ _ => rfl⟩
    by_contra no
    exact fail ⟨u,by omega,fun b eq => by
      by_contra h'
      exact no ⟨b,by omega,eq⟩⟩
  let E := fun a : Hist X => (ball X t).image fun w => f (a+w)
  have z : (0 : Hist X) ∈ ball X t := by simp [mass]
  obtain ⟨a,ha,hmin⟩ := (ball X t).exists_min_image (fun a => (E a).card) ⟨0,z⟩
  have ma := ball_iff.mp ha
  let x := f a
  let u := a + one x 1
  have mu : mass u ≤ t+1 := by simp [u, ma]
  obtain ⟨b,hb,eq⟩ := shorten u mu
  have sub : E b ⊂ E a := by
    constructor
    · intro y hy
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
      have mw := ball_iff.mp hw
      obtain ⟨v,hv,ev⟩ := shorten (one x 1 + w) (by simp; omega)
      apply mem_image.mpr
      refine ⟨v,ball_iff.mpr hv,?_⟩
      rw [← eq w mw, add_comm a v, ← ev a ma, add_comm _ a, ← add_assoc]
    · intro inc
      have hx : x ∈ E a := mem_image.mpr ⟨0,z,by simp [x]⟩
      obtain ⟨w,hw,he⟩ := mem_image.mp (inc hx)
      have mw := ball_iff.mp hw
      have bad := avoids (u+w) (by rw [mass_add]; omega)
      rw [eq w mw, he] at bad
      simp [u,one] at bad
  exact (Nat.not_lt.mpr (hmin b (ball_iff.mpr hb))) (card_lt_card sub)

def energy (u : Hist X) := ∑ i, u i ^ 2

omit [DecidableEq X] in
theorem convexity {a b c : Hist X} (ha : ∀ i, a i ≤ c i) (hb : ∀ i, b i ≤ c i)
    (diff : a ≠ b) :
    energy c + energy c < energy (a+(c-b)) + energy (b+(c-a)) := by
  unfold energy
  rw [← sum_add_distrib, ← sum_add_distrib]
  have mid (i : X) : (a+(c-b)) i + (b+(c-a)) i = c i + c i := by
    simp only [Pi.add_apply, Pi.sub_apply]
    have := ha i
    have := hb i
    omega
  apply sum_lt_sum
  · intro i _
    generalize hu : (a+(c-b)) i = u
    generalize hv : (b+(c-a)) i = v
    have h := mid i
    rw [hu,hv] at h
    nlinarith [congrArg (fun x : ℕ => x^2) h, sq_nonneg ((u : ℤ) - v)]
  · obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := by
      by_contra h
      exact diff (funext fun i => by by_contra ne; exact h ⟨i,ne⟩)
    refine ⟨i,mem_univ i,?_⟩
    have ne : (a+(c-b)) i ≠ (b+(c-a)) i := by
      simp only [Pi.add_apply, Pi.sub_apply]
      have := ha i
      have := hb i
      omega
    generalize hu : (a+(c-b)) i = u at *
    generalize hv : (b+(c-a)) i = v at *
    have h := mid i
    rw [hu,hv] at h
    rcases lt_or_gt_of_ne ne with hl|hl <;>
      nlinarith [congrArg (fun x : ℕ => x^2) h]

variable [Fintype Q]
/-- Only the states at one cut and their common continuations enter the lower bound. -/
theorem box (t : ℕ) (f : Hist X → X) (code : Hist X → Q)
    (avoids : ∀ u, mass u ≤ 2*t+1 → u (f u) = 0)
    (tests : ∀ a b, mass a ≤ t+1 → mass b ≤ t+1 →
      code a = code b → same f (2*t+1) a b) :
    ∃ c, mass c = t+1 ∧ (∀ b, same f t c b → t+1 ≤ mass b) ∧
      (∏ i, (c i+1)) ≤ Fintype.card Q := by
  classical
  obtain ⟨u,hu,short⟩ := necessary f t avoids
  let R := (ball X (t+1)).filter fun c => same f t u c
  have mem : u ∈ R := mem_filter.mpr ⟨ball_iff.mpr hu.le, fun _ _ => rfl⟩
  obtain ⟨c,hc,high⟩ := R.exists_max_image energy ⟨u,mem⟩
  obtain ⟨bd,eq⟩ := mem_filter.mp hc
  have mc := Nat.le_antisymm (ball_iff.mp bd) (short c eq)
  have lo (b) (h : same f t c b) := short b fun w hw => (eq w hw).trans (h w hw)
  refine ⟨c,mc,lo,?_⟩
  let box := Fintype.piFinset fun i => range (c i+1)
  have inside {a} (h : a ∈ box) : ∀ i, a i ≤ c i :=
    fun i => Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp h i))
  have move {a b} (ha : a ∈ box) (hb : b ∈ box) (e : code a = code b) :
      energy (a+(c-b)) ≤ energy c := by
    have mab := tests a b ((mass_mono (inside ha)).trans mc.le)
      ((mass_mono (inside hb)).trans mc.le) e
    have cb : b + (c-b) = c := by
      funext i
      exact Nat.add_sub_of_le (inside hb i)
    have mb : mass b + mass (c-b) = t+1 := by rw [← mass_add,cb,mc]
    have eq' : same f t c (a+(c-b)) := by
      intro w hw
      have h := mab ((c-b)+w) (by rw [mass_add]; omega)
      rw [← add_assoc, ← add_assoc b, cb] at h
      exact h.symm
    have ca : a + (c-a) = c := by
      funext i
      exact Nat.add_sub_of_le (inside ha i)
    have ma : mass a + mass (c-a) = t+1 := by rw [← mass_add,ca,mc]
    have eq'' : same f t c (b+(c-a)) := by
      intro w hw
      have h := mab ((c-a)+w) (by rw [mass_add]; omega)
      rw [← add_assoc, ← add_assoc b, ca] at h
      exact h
    have low := lo _ eq''
    rw [mass_add] at low
    exact high _ (mem_filter.mpr ⟨ball_iff.mpr (by rw [mass_add]; omega),
      fun w hw => (eq w hw).trans (eq' w hw)⟩)
  have inj : Set.InjOn code ↑box := by
    intro a ha b hb e
    by_contra ne
    exact (Nat.not_lt.mpr (Nat.add_le_add (move ha hb e) (move hb ha e.symm)))
      (convexity (inside ha) (inside hb) ne)
  have sz := card_le_card_of_injOn (t:=univ) code (fun a _ => mem_univ _) inj
  simpa [box,Fintype.card_piFinset] using sz

def concentrated (s d : ℕ) := (s+1)^(d/s) * (d%s+1)

theorem add_cost (s d a : ℕ) (pos : 0 < s) (cap : a ≤ s) :
    concentrated s (a+d) ≤ (a+1) * concentrated s d := by
  have basic := Nat.div_add_mod d s
  have rem := Nat.mod_lt d pos
  have step (k : ℕ) : (k+1)*s = s*k+s := by rw [Nat.mul_comm, Nat.mul_succ]
  unfold concentrated
  rw [mul_left_comm (a+1)]
  by_cases h : a + d%s < s
  · have eq : (a+d)/s = d/s :=
      Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) (by rw [step]; omega)
    have mod : (a+d)%s = a + d%s := by
      have := Nat.div_add_mod (a+d) s
      rw [eq] at this
      omega
    rw [eq,mod]
    exact Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le (a*(d%s))])
  · have eq : (a+d)/s = d/s+1 :=
      Nat.div_eq_of_lt_le (by rw [step]; omega) (by rw [step, Nat.mul_succ]; omega)
    have mod : (a+d)%s + s = a + d%s := by
      have := Nat.div_add_mod (a+d) s
      rw [eq, Nat.mul_succ] at this
      omega
    rw [eq,pow_succ,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    nlinarith [Nat.mul_le_mul_left s mod.le,
      Nat.mul_le_mul_left (s-a) rem.le, Nat.sub_add_cancel cap,
      congrArg (fun v => v * (d%s)) (Nat.sub_add_cancel cap),
      congrArg (fun v => v * s) (Nat.sub_add_cancel cap)]

omit [DecidableEq X] in
theorem product_bound {s : ℕ} (pos : 0 < s) (c : Hist X) (cap : ∀ i, c i ≤ s) :
    concentrated s (mass c) ≤ ∏ i, (c i+1) := by
  classical
  unfold mass
  suffices ∀ S : Finset X, concentrated s (∑ i ∈ S, c i) ≤ ∏ i ∈ S, (c i+1) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp [concentrated]
  | @insert i S hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact (add_cost _ _ _ pos (cap i)).trans (Nat.mul_le_mul_left _ ih)

omit [Fintype X] in
@[simp] theorem hist_append (u v : List X) : hist (u++v) = hist u + hist v := by
  funext i
  exact List.count_append _ _ _

theorem spell (c : Hist X) : ∃ w, List.length w = mass c ∧ hist w = c := by
  suffices ∀ S : Finset X, ∃ w, List.length w = ∑ i ∈ S, c i ∧
      ∀ i, hist w i = if i ∈ S then c i else 0 by
    obtain ⟨w,hw,h⟩ := this univ
    exact ⟨w,hw,funext fun i => by simp [h]⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨[],by simp,fun i => by simp [hist]⟩
  | @insert i S hi ih =>
    obtain ⟨w,hw,h⟩ := ih
    refine ⟨List.replicate (c i) i ++ w,by simp [hw,sum_insert hi],fun j => ?_⟩
    rw [hist_append,Pi.add_apply,h]
    by_cases e : i = j
    · subst j
      simp [hist,List.count_replicate,hi]
    · simp [hist,List.count_replicate,e,Ne.symm e]

def padded (z : X) (r : ℕ) (u : Hist X) := u + one z (r-mass u)

theorem fill (z : X) (r : ℕ) (a : Hist X) (h : mass a ≤ r) :
    ∃ w, List.length w = r ∧ hist w = padded z r a := by
  obtain ⟨w,len,eq⟩ := spell (padded z r a)
  exact ⟨w,by simpa [padded,Nat.add_sub_of_le h] using len,eq⟩

theorem pad_join (z : X) (r d : ℕ) (a u : Hist X) (ha : mass a ≤ d)
    (hu : mass u ≤ r-d) (hr : d ≤ r) :
    padded z d a + padded z (r-d) u = padded z r (a+u) := by
  unfold padded
  rw [mass_add]
  funext i
  simp only [Pi.add_apply,one]
  split <;> omega

variable (δ : Q → X → Q) (q : Q) (out : Q → X)
    (answer : Hist X → X)
def terminal (r : ℕ) := ∀ w : List X, w.length = r →
  out (w.foldl δ q) = answer (hist w) ∧ hist w (answer (hist w)) = 0

theorem terminal_box (z : X) {r t : ℕ} (room : 3*t+2 ≤ r)
    (ok : terminal δ q out answer r) :
    ∃ c, mass c = t+1 ∧
      (∀ b, same (answer ∘ padded z r) t c b → t+1 ≤ mass b) ∧
      (∏ i, (c i+1)) ≤ Fintype.card Q := by
  classical
  let rep (a : Hist X) : List X :=
    if h : mass a ≤ t+1 then (fill z (t+1) a h).choose else []
  have prop (a : Hist X) (h : mass a ≤ t+1) :
      (rep a).length = t+1 ∧ hist (rep a) = padded z (t+1) a := by
    simp only [rep,dif_pos h]
    exact (fill z (t+1) a h).choose_spec
  apply box t _ (fun a => (rep a).foldl δ q)
  · intro u hu
    obtain ⟨w,len,h⟩ := fill z r u (by omega)
    have good := (ok w len).2
    rw [h] at good
    simp only [Function.comp_apply]
    exact Nat.eq_zero_of_add_eq_zero_right good
  · intro a b ha hb eq u hu
    have hu' : mass u ≤ r-(t+1) := by omega
    obtain ⟨w,len,h⟩ := fill z (r-(t+1)) u hu'
    have go (v : Hist X) (hv : mass v ≤ t+1) :
        out (w.foldl δ ((rep v).foldl δ q)) = answer (padded z r (v+u)) := by
      obtain ⟨lv,ev⟩ := prop v hv
      have hit := (ok (rep v ++ w) (by rw [List.length_append,lv,len]; omega)).1
      rwa [List.foldl_append,hist_append,ev,h,pad_join z r (t+1) v u hv hu' (by omega)] at hit
    exact (go a ha).symm.trans (by rw [show (rep a).foldl δ q = (rep b).foldl δ q from eq]; exact go b hb)

def profile (h p : ℕ) (u : Hist X) := fun i => (min (u i) h, u i % p)

theorem pad_period {r t h p : ℕ} (room : 3*t+2 ≤ r)
    (z x : X) (c w : Hist X) (mc : mass c = t+1) (mw : mass w ≤ t)
    (big : h+p ≤ c x) :
    profile h p (padded z r (c+w)) =
      profile h p (padded z r ((c - one x p)+w)) := by
  have remove : c - one x p + one x p = c := by
    funext i
    simp only [Pi.add_apply,Pi.sub_apply,one]
    split
    · subst i; omega
    · omega
  have less : mass (c - one x p) + p = mass c := by
    simpa using congrArg mass remove
  have lim := coordinate c x
  funext i
  simp only [profile,padded,mass_add,Pi.add_apply,Pi.sub_apply,one]
  by_cases hx : x = i
  · subst i
    rw [if_pos rfl]
    by_cases hz : z = x
    · simp only [if_pos hz]
      have e : c x + w x + (r-(mass c + mass w)) =
          c x - p + w x + (r-(mass (c - one x p) + mass w)) := by omega
      rw [e]
    · simp only [if_neg hz,Nat.add_zero,min_eq_right (show h ≤ c x + w x by omega),
        min_eq_right (show h ≤ c x - p + w x by omega)]
      conv => lhs; arg 2; lhs; rw [show c x + w x = (c x - p + w x) + p by omega]
      rw [Nat.add_mod_right]
  · simp only [if_neg hx, Nat.sub_zero]
    by_cases hz : z = i
    · simp only [if_pos hz]
      generalize (c i + w i) = u
      have e : r-(mass (c - one x p) + mass w) = r-(mass c + mass w) + p := by omega
      rw [e]
      simp only [min_eq_right (show h ≤ u + (r-(mass c + mass w)) by omega),
        min_eq_right (show h ≤ u + (r-(mass c + mass w)+p) by omega)]
      rw [← Nat.add_assoc,Nat.add_mod_right]
    · simp only [if_neg hz]

/-- The answer can see each count up to h and its residue modulo p thereafter. -/
theorem profile_bound (z : X) {r t h p : ℕ} (room : 3*t+2 ≤ r) (hp : 0 < h) (pp : 0 < p)
    (ok : terminal δ q out answer r)
    (stable : ∀ u v, mass u = r → mass v = r →
      profile h p u = profile h p v → answer u = answer v) :
    concentrated (h+p-1) (t+1) ≤ Fintype.card Q := by
  obtain ⟨c,mc,lo,sz⟩ := terminal_box δ q out answer z room ok
  rw [← mc]
  refine (product_bound (s:=h+p-1) (by omega) c ?_).trans sz
  intro x
  by_contra bad
  have big : h+p ≤ c x := by omega
  have remove : c - one x p + one x p = c := by
    funext i
    simp only [Pi.add_apply,Pi.sub_apply,one]
    split
    · subst i; omega
    · omega
  have less : mass (c - one x p) + p = mass c := by
    simpa using congrArg mass remove
  apply absurd (lo (c - one x p) ?_) (by omega)
  intro w mw
  apply stable
  · simp only [padded,mass_add,mass_one]; omega
  · simp only [padded,mass_add,mass_one]; omega
  · exact pad_period room z x c w mc mw big

/-! ## Growing a test alphabet by observing answers (Proposition 13)

Use an ordered block index and a positive level. A step specifies the
query support, the chosen block and the conditions on earlier blocks.
The upper bound permits any query support contained in the transcript.
The length limit and the construction achieving equality are in the paper. -/

namespace Generated

abbrev Alphabet := Finset (ℕ × ℕ)
def blocks (A : Alphabet) := A.image Prod.fst
def high (A : Alphabet) (i : ℕ) : ℕ :=
  A.sup (fun x => if x.1 = i then x.2 else 0)

variable {A S V : Alphabet} {b q i y : ℕ}

theorem hasBlock (h : (i,y) ∈ A) : i ∈ blocks A :=
  mem_image.mpr ⟨_,h,rfl⟩

theorem attained (A : Alphabet) (i : ℕ) (h : high A i ≠ 0) :
    (i, high A i) ∈ A := by
  have ne : A.Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty] at h
    simp [high] at h
  obtain ⟨⟨j,k⟩,mem,eq⟩ := exists_mem_eq_sup A ne
    (fun x => if x.1 = i then x.2 else 0)
  change high A i = if j=i then k else 0 at eq
  split at eq
  next e => subst j; rw [eq]; exact mem
  next => exact (h eq).elim

theorem fresh (Q : Alphabet) (i : ℕ) : (i,high Q i+1) ∉ Q := by
  intro mem
  have impossible : high Q i+1 ≤ high Q i := by
    have h := le_sup (f := fun x : ℕ × ℕ => if x.1 = i then x.2 else 0) mem
    simpa [high] using h
  omega

inductive Run (S : Alphabet) (b : ℕ) : ℕ → Alphabet → Prop
  | beginRun : Run S b 0 S
  | call {q A} (h : Run S b q A) {Q : Alphabet} {i : ℕ} (avail : Q ⊆ A)
      (earlier : ∀ j < i, (j,b) ∈ Q) (openBlock : high Q i < b) :
      Run S b (q+1) (insert (i,high Q i+1) A)

theorem Run.budget (r : Run S b q A) : S ⊆ A ∧ A.card ≤ S.card + q := by
  induction r with
  | beginRun => exact ⟨Subset.rfl,by omega⟩
  | call _ _ _ _ ih =>
    exact ⟨fun _ mem => mem_insert_of_mem (ih.1 mem),
      (card_insert_le _ _).trans (by omega)⟩

/-- Without a seed in this block the entire chain has to be acquired,
even when a later query omits earlier answers. -/
theorem Run.chain (r : Run S b q A) (absent : i ∉ blocks S) (hy : (i,y) ∈ A) :
    (∀ j < i, (j,b) ∈ A) ∧ (∀ k, 0 < k → k ≤ y → (i,k) ∈ A) := by
  induction r generalizing y with
  | beginRun => exact (absent (hasBlock hy)).elim
  | @call _ A _ Q x available early _ ih =>
    rcases mem_insert.mp hy with e|old
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      refine ⟨fun j hj => mem_insert_of_mem (available (early j hj)),?_⟩
      intro k pos le
      by_cases last : k = high Q i+1
      · rw [last]; exact mem_insert_self _ _
      · have m := available (attained Q i (by omega))
        exact mem_insert_of_mem ((ih m).2 k pos (by omega))
    · have oldData := ih old
      exact ⟨fun j hj => mem_insert_of_mem (oldData.1 j hj),
        fun k hk h => mem_insert_of_mem (oldData.2 k hk h)⟩

def paid (S A : Alphabet) (b : ℕ) :=
  (blocks A).filter (fun i => i ∉ blocks S ∧ (i,b) ∈ A)

theorem Run.cost (r : Run S b q A) :
    (paid S A b).card * b ≤ q ∧ (blocks A \ paid S A b).card ≤ S.card + 1 := by
  let P := paid S A b
  let levels := (range b).image Nat.succ
  have cnt : levels.card = b := by
    exact (card_image_of_injective _ Nat.succ_injective).trans (card_range _)
  have subset : P ×ˢ levels ⊆ A \ S := by
    rintro ⟨j,k⟩ mem
    obtain ⟨hj,hk⟩ := mem_product.mp mem
    obtain ⟨_,ns,full⟩ := mem_filter.mp hj
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hk
    exact mem_sdiff.mpr ⟨(r.chain ns full).2 _ (Nat.succ_pos l) (mem_range.mp hl),
      fun s => ns (hasBlock s)⟩
  constructor
  · have le := card_le_card subset
    rw [card_product,cnt] at le
    have me := card_sdiff_add_card_eq_card r.budget.1
    exact le.trans (by have := r.budget.2; omega)
  · let T := (blocks A \ P) \ blocks S
    have pair : ∀ j ∈ T, ∀ k ∈ T, j < k → False := by
      intro j hj k hk lt
      obtain ⟨jm,jns⟩ := mem_sdiff.mp hj
      obtain ⟨km,kns⟩ := mem_sdiff.mp hk
      obtain ⟨ja,jp⟩ := mem_sdiff.mp jm
      obtain ⟨⟨x,y⟩,m,e⟩ := mem_image.mp (mem_sdiff.mp km).1
      change x=k at e
      subst x
      exact jp (mem_filter.mpr ⟨ja,jns,(r.chain kns m).1 j lt⟩)
    have one : T.card ≤ 1 := card_le_one.mpr (by
      intro j hj k hk
      by_cases e : j < k
      · exact (pair j hj k hk e).elim
      by_cases f : k < j
      · exact (pair k hk j hj f).elim
      omega)
    have sub : blocks A \ P ⊆ blocks S ∪ T := by
      intro i mem
      by_cases h : i ∈ blocks S
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem,h⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le one))

def choices (A : Alphabet) (i : ℕ) : Finset ℕ :=
  insert 0 ((A.filter (fun x => x.1 = i)).image Prod.snd)

theorem high_choice (sub : V ⊆ A) (i : ℕ) : high V i ∈ choices A i := by
  by_cases zero : high V i = 0
  · rw [zero]; exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_image.mpr ⟨(i,high V i),
      mem_filter.mpr ⟨sub (attained V i zero),rfl⟩,rfl⟩)

theorem other (sub : V ⊆ A) (miss : i ∉ blocks A) : high V i = 0 := by
  by_contra nz
  exact miss (hasBlock (sub (attained V i nz)))

theorem positive (non : V.Nonempty) (sub : V ⊆ A)
    (valid : ∀ x ∈ A, 0 < x.2) : high V ≠ high ∅ := by
  obtain ⟨⟨j,k⟩,mem⟩ := non
  have pos : 0 < k := valid _ (sub mem)
  have h : k ≤ high V j := by
    have le := le_sup (f := fun x : ℕ × ℕ => if x.1 = j then x.2 else 0) mem
    simpa [high] using le
  intro e
  rw [e] at h
  simp [high] at h
  omega

theorem union_eq (U V W : Alphabet) (eq : high U = high V) :
    high (U ∪ W) = high (V ∪ W) := by
  funext i
  have e := congrFun eq i
  unfold high at *
  rw [sup_union, sup_union,e]

/-- A family of distinct responses to arbitrary common suffixes. -/
def Separates (F : (ℕ → ℕ) → ℕ × ℕ) (B : Finset Alphabet) :=
  ∀ U ∈ B, ∀ V ∈ B, (∀ W : Alphabet, F (high (U ∪ W)) = F (high (V ∪ W))) → U = V

theorem residuals (A : Alphabet) (valid : ∀ x ∈ A, 0 < x.2)
    (F : (ℕ → ℕ) → ℕ × ℕ) (B : Finset Alphabet)
    (supports : ∀ U ∈ B, U ⊆ A ∧ U.Nonempty) (apart : Separates F B) :
    B.card+1 ≤ ∏ i ∈ blocks A, (choices A i).card := by
  classical
  let code : Alphabet → (i : ℕ) → i ∈ blocks A → ℕ := fun U i _ => high U i
  have c : ∀ U ∈ insert ∅ B, U ⊆ A := by
    intro U hu
    rcases mem_insert.mp hu with rfl|m
    · exact empty_subset _
    · exact (supports U m).1
  have hit : ∀ U ∈ insert ∅ B, code U ∈ (blocks A).pi (choices A) := by
    intro U hu
    exact mem_pi.mpr (fun i _ => high_choice (c _ hu) i)
  have inj : Set.InjOn code (↑(insert ∅ B : Finset Alphabet)) := by
    intro U hu V hv eq
    have same : high U = high V := by
      funext i
      by_cases seen : i ∈ blocks A
      · exact congrFun (congrFun eq i) seen
      · exact (other (c _ hu) seen).trans (other (c _ hv) seen).symm
    rcases mem_insert.mp hu with rfl|mu <;> rcases mem_insert.mp hv with rfl|mv
    · rfl
    · exact (positive (supports V mv).2 (supports V mv).1 valid same.symm).elim
    · exact (positive (supports U mu).2 (supports U mu).1 valid same).elim
    · exact apart U mu V mv (fun W => congrArg F (union_eq U V W same))
  have e := card_le_card_of_injOn code hit inj
  have nil : ∅ ∉ B := by
    intro hn
    have := (supports ∅ hn).2
    simp at this
  rw [card_insert_of_not_mem nil,card_pi] at e
  exact e

theorem choices_card (A : Alphabet) (valid : ∀ x ∈ A, 0 < x.2) (i : ℕ) :
    (choices A i).card = (A.filter (fun x => x.1 = i)).card+1 := by
  let S := A.filter (fun x => x.1 = i)
  have nz : 0 ∉ S.image Prod.snd := by
    intro h
    obtain ⟨x,hx,eq⟩ := mem_image.mp h
    exact (Nat.ne_of_gt (valid _ (mem_filter.mp hx).1)) eq
  have inj : Set.InjOn Prod.snd (S : Set (ℕ × ℕ)) := by
    intro x hx y hy eq
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) eq
  exact (card_insert_of_not_mem nz).trans (congrArg Nat.succ (card_image_of_injOn inj))

theorem total (A : Alphabet) :
    (∑ i ∈ blocks A, (A.filter (fun x => x.1 = i)).card) = A.card :=
  (card_eq_sum_card_fiberwise (f := Prod.fst) (fun x hx => mem_image.mpr ⟨x,hx,rfl⟩)).symm

/-- A common suffix tests coordinate i. The caller supplies earlier
terminals (and only padding away from i). The full block number is
part of the label, so even a terminal maximum is distinguishable. -/
def IsResult (b : ℕ) (m : ℕ → ℕ) (x : ℕ × ℕ) : Prop :=
  (∀ j < x.1, m j = b) ∧ m x.1 < b ∧ x.2 = m x.1 + 1

theorem distinguish {U V W : Alphabet} {x y : ℕ × ℕ}
    (earlier : ∀ j < i, high W j = b) (clear : high W i = 0)
    (diff : high U i ≠ high V i)
    (left : IsResult b (high (U ∪ W)) x) (right : IsResult b (high (V ∪ W)) y) :
    x ≠ y := by
  intro eq
  subst y
  have upper : ∀ j, high (U ∪ W) j = max (high U j) (high W j) := by
    intro j
    exact sup_union
  have lower : ∀ j, high (V ∪ W) j = max (high V j) (high W j) := by
    intro j
    exact sup_union
  rcases Nat.lt_trichotomy x.1 i with lt|e|gt
  · have := left.2.1
    rw [upper,earlier _ lt] at this
    omega
  · have a := left.2.2
    have c := right.2.2
    rw [e,upper,clear] at a
    rw [e,lower,clear] at c
    omega
  · have a := left.1 i gt
    have c := right.1 i gt
    rw [upper,clear] at a
    rw [lower,clear] at c
    omega

theorem full {i : ℕ} (r : Run S b q A) (paidHere : i ∈ paid S A b)
    (valid : ∀ x ∈ A, 0 < x.2 ∧ x.2 ≤ b) :
    (A.filter (fun x => x.1 = i)).card = b := by
  obtain ⟨_,ns,m⟩ := mem_filter.mp paidHere
  have e : A.filter (fun x => x.1 = i) =
      (range b).image (fun n => (i,n+1)) := by
    ext ⟨j,k⟩
    constructor
    · intro h
      obtain ⟨ha,he⟩ := mem_filter.mp h
      have hk : 0 < k ∧ k ≤ b := valid _ ha
      change j=i at he
      subst j
      exact mem_image.mpr ⟨k-1,mem_range.mpr (by omega),Prod.ext rfl (by simp; omega)⟩
    · intro h
      obtain ⟨n,hn,e⟩ := mem_image.mp h
      rw [← e]
      exact mem_filter.mpr ⟨(r.chain ns m).2 _ (Nat.succ_pos n) (mem_range.mp hn),rfl⟩
  rw [e,card_image_of_injective]
  · exact card_range _
  · intro u v h
    exact Nat.succ.inj (Prod.mk.inj h).2

end Generated

end MissingItems.Frequency
