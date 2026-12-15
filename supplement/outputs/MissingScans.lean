import Mathlib.Data.List.Nodup

/-!
The two clipped simulations and the stack patch used in Section 7 of PUB33.
We compare *the same chunk* with full counters and with table inputs.
No property of the surrounding forest is assumed. Invalid negative counters
are harmless here. All returned displacements are signed.
-/

namespace MissingItems.Scans

/-- Equal in the window, indistinguishable beyond each end. -/
def Near (w : ℕ) (a b : ℤ) : Prop :=
  a = b ∨ (w < a ∧ w < b) ∨ (a < -(w : ℤ) ∧ b < -(w : ℤ))

def clip (w : ℕ) (a : ℤ) : ℤ := max (-(w : ℤ)-1) (min a (w+1))

theorem near_clip (w : ℕ) (a : ℤ) : Near w a (clip w a) := by
  unfold Near clip
  omega

theorem Near.shift {p q : ℕ} {a b k : ℤ}
    (h : Near p a b) (low : -(p : ℤ) + q ≤ k) (high : k ≤ (p : ℤ) - q) :
    Near q (a+k) (b+k) := by
  unfold Near at *
  omega

theorem Near.zero {w : ℕ} {a b : ℤ} (h : Near w a b) : a = 0 ↔ b = 0 := by
  unfold Near at h
  omega

abbrev Digit := Fin 4
abbrev Mask := Digit → Bool

inductive Token where
  | marker | enter | leave | down (x : Digit) | up | hits (m : Mask)

open Token

def rootStep : Token → ℤ
  | marker => -1
  | _ => 0

def depthStep : Token → ℤ
  | down _ => 1
  | up => -1
  | _ => 0

def badStep (b : ℤ) (x : Digit) : Token → ℤ
  | down y => if b = 0 ∧ x = y then 0 else 1
  | up => if b = 0 then 0 else -1
  | _ => 0

def setHit (a b : ℤ) (x : Digit) : Token → Token
  | hits m => if a = 0 ∧ b = 0 then hits (fun y => if y = x then true else m y) else hits m
  | u => u

/-- a is target root minus current root. d is depth relative to the cut.
b is the length of the suffix beginning at the first mismatch.
The other two counter deltas depend only on the input tokens. -/
def mark (digits : ℤ → Digit) (d a b : ℤ) : List Token → List Token × ℤ
  | [] => ([], 0)
  | u :: us =>
    let δ := badStep b (digits d) u
    let r := mark digits (d+depthStep u) (a+rootStep u) (b+δ) us
    (setHit a b (digits d) u :: r.1, δ+r.2)

theorem mark_congr {xs : List Token} {h : ℕ} {f g : ℤ → Digit}
    (digits : ∀ i : ℤ, -(h : ℤ) ≤ i → i ≤ (h : ℤ) → f i = g i)
    {n : ℕ} {d a a' b b' : ℤ}
    (fit : xs.length ≤ n) (lo : -(h : ℤ) + n ≤ d) (hi : d ≤ (h : ℤ) - n)
    (ha : Near n a a') (hb : Near n b b') :
    mark f d a b xs = mark g d a' b' xs := by
  induction xs generalizing n d a a' b b' with
  | nil => rfl
  | cons u us ih =>
    simp only [List.length_cons] at fit
    have digit := digits d (by omega) (by omega)
    have same : badStep b (f d) u = badStep b' (g d) u := by
      cases u <;> simp [badStep, digit, hb.zero]
    have equal : setHit a b (f d) u = setHit a' b' (g d) u := by
      cases u <;> simp [setHit, digit, ha.zero, hb.zero]
    have sr : -1 ≤ rootStep u ∧ rootStep u ≤ 1 := by
      cases u <;> simp [rootStep]
    have sd : -1 ≤ depthStep u ∧ depthStep u ≤ 1 := by
      cases u <;> simp [depthStep]
    have sb : -1 ≤ badStep b' (g d) u ∧ badStep b' (g d) u ≤ 1 := by
      cases u <;> simp [badStep] <;> split <;> omega
    have tail := ih (n := n-1) (d := d+depthStep u) (by omega) (by omega) (by omega)
      (ha.shift (k := rootStep u) (by omega) (by omega))
      (hb.shift (k := badStep b' (g d) u) (by omega) (by omega))
    simp only [mark, same, equal, tail]

/-- A clipped table and any padded window agreeing through distance h
return the correct tokens and the exact *change* in mismatch length. -/
theorem mark_window {xs : List Token} {h : ℕ} {f g : ℤ → Digit}
    (fit : xs.length ≤ h) (digits : ∀ i : ℤ, -(h : ℤ) ≤ i → i ≤ (h : ℤ) → f i = g i)
    (a b : ℤ) :
    mark f 0 a b xs = mark g 0 (clip h a) (clip h b) xs :=
  mark_congr digits fit (by omega) (by omega) (near_clip h a) (near_clip h b)

/-- A chunk never inspects a popped value. The head is the top. -/
inductive Op (α : Type) where
  | push (x : α) | pop

open Op

variable {α : Type}

def exec (s : List α) : List (Op α) → List α
  | [] => s
  | push x :: xs => exec (x :: s) xs
  | pop :: xs => exec s.tail xs

def pops : List (Op α) → ℕ
  | [] => 0
  | push _ :: xs => pops xs
  | pop :: xs => pops xs + 1

def pushes : List (Op α) → ℕ
  | [] => 0
  | push _ :: xs => pushes xs + 1
  | pop :: xs => pushes xs

/-- Reduce a sequence of stack operations to one patch without seeing the stack.
Here a right fold cancels a push against a deletion in the remaining suffix. -/
def patch : List (Op α) → ℕ × List α
  | [] => (0, [])
  | pop :: xs => ((patch xs).1 + 1, (patch xs).2)
  | push x :: xs =>
    match patch xs with
    | (0, t) => (0, t ++ [x])
    | (k+1, t) => (k, t)

theorem patch_apply (xs : List (Op α)) (s : List α) :
    exec s xs = (patch xs).2 ++ s.drop (patch xs).1 := by
  induction xs generalizing s with
  | nil => simp [exec, patch]
  | cons a xs ih =>
    cases a with
    | pop =>
      rw [exec, ih]
      cases s <;> simp [patch]
    | push x =>
      rw [exec, ih]
      obtain ⟨k, t, ht⟩ : ∃ k t, patch xs = (k, t) := ⟨_, _, rfl⟩
      cases k <;> simp [patch, ht]

theorem patch_sizes (xs : List (Op α)) :
    (patch xs).1 ≤ pops xs ∧ (patch xs).2.length ≤ pushes xs := by
  induction xs with
  | nil => simp [patch, pops, pushes]
  | cons a xs ih =>
    obtain ⟨k, t, ht⟩ : ∃ k t, patch xs = (k, t) := ⟨_, _, rfl⟩
    simp only [ht] at ih
    cases a <;> cases k <;> simp [patch, ht, pops, pushes] <;> omega

/-- Serialize just the unhit slots, in order. -/
def free (m : Mask) : List Digit := [0,1,2,3].filter (fun x => !m x)

theorem free_cap (m : Mask) : (free m).length ≤ 4 :=
  List.length_filter_le _ _

def offer (l r : ℤ) : List Digit → List (Op Token)
  | [] => []
  | x :: xs =>
    let tail := offer (l-1) (r-1) xs
    if l ≤ 0 ∧ 0 < r then push (down x) :: push (hits (fun _ => false)) :: push up :: tail
    else tail

theorem offer_congr {xs : List Digit} {w : ℕ} {l l' r r' : ℤ}
    (fit : xs.length ≤ w) (left : Near w l l') (right : Near w r r') :
    offer l r xs = offer l' r' xs := by
  induction xs generalizing w l l' r r' with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at fit
    have same : (l ≤ 0 ∧ 0 < r) ↔ (l' ≤ 0 ∧ 0 < r') := by
      unfold Near at *
      omega
    have step : offer (l-1) (r-1) xs = offer (l'-1) (r'-1) xs :=
      ih (w := w-1) (by omega)
        (left.shift (k := -1) (by omega) (by omega))
        (right.shift (k := -1) (by omega) (by omega))
    simp only [offer, same, step]

theorem offer_size (xs : List Digit) (l r : ℤ) :
    pops (offer l r xs) = 0 ∧ pushes (offer l r xs) ≤ 3*xs.length := by
  induction xs generalizing l r with
  | nil => simp [offer, pushes, pops]
  | cons x xs ih =>
    have t := ih (l-1) (r-1)
    simp only [offer, List.length_cons]
    split <;> (try simp only [pushes, pops]) <;> omega

/-- None resets the pending count to zero. A signed shift otherwise. -/
structure Packet where
  advance : ℕ
  shift : Option ℤ
  trace : List (Op Token)

def Packet.next (p : Packet) (c : ℤ) : ℤ :=
  match p.shift with
  | none => 0
  | some k => c+k

def send (c l r : ℤ) : Token → Packet
  | marker => ⟨0, some 0, [push marker]⟩
  | enter => ⟨0, some 1, [push enter]⟩
  | down x => ⟨0, some 1, [push (down x)]⟩
  | hits m =>
    let q := offer l r (free m)
    ⟨(free m).length, if q.isEmpty then some 0 else none, q⟩
  | u => if c = 0 then ⟨0, some 0, [push u]⟩ else ⟨0, some (-1), [pop]⟩

theorem send_same {n : ℕ} {c c' l l' r r' : ℤ}
    (count : Near (n+1) c c') (left : Near (4*(n+1)) l l')
    (right : Near (4*(n+1)) r r') (u : Token) : send c l r u = send c' l' r' u := by
  cases u with
  | hits m =>
    have fit := free_cap m
    have equal := offer_congr (xs := free m) (by omega) left right
    simp only [send, equal]
  | _ => simp [send, count.zero]

theorem send_bounds (c l r : ℤ) (u : Token) :
    let q := send c l r u
    q.advance ≤ 4 ∧ (∀ k ∈ q.shift, -1 ≤ k ∧ k ≤ 1) ∧
      pops q.trace ≤ 1 ∧ pushes q.trace ≤ 12 := by
  cases u with
  | hits m =>
    have bound := free_cap m
    have size := offer_size (free m) l r
    simp only [send]
    split <;> simp [bound, size.1] <;> omega
  | _ => by_cases h : c = 0 <;> simp [send, h, pops, pushes]

/-- A packet per old token. Clean ranks advance by at most four,
pending count by at most one except for an absolute reset. -/
def plan (c l r : ℤ) : List Token → List Packet
  | [] => []
  | u :: xs =>
    let q := send c l r u
    q :: plan (q.next c) (l-q.advance) (r-q.advance) xs

theorem plan_congr {xs : List Token} {h : ℕ} {c c' l l' r r' : ℤ}
    (fit : xs.length ≤ h) (count : Near h c c')
    (left : Near (4*h) l l') (right : Near (4*h) r r') :
    plan c l r xs = plan c' l' r' xs := by
  induction xs generalizing h c c' l l' r r' with
  | nil => rfl
  | cons u xs ih =>
    cases h with
    | zero => simp at fit
    | succ n =>
      simp only [List.length_cons] at fit
      let q := send c l r u
      have adv : q.advance ≤ 4 := (send_bounds c l r u).1
      have hs : ∀ k ∈ q.shift, -1 ≤ k ∧ k ≤ 1 := (send_bounds c l r u).2.1
      have step : Near n (q.next c) (q.next c') := by
        unfold Packet.next
        cases hx : q.shift with
        | none => exact Or.inl rfl
        | some k =>
          have hk := hs k (by simp [hx])
          exact count.shift (by omega) (by omega)
      have ll := left.shift (q := 4*n) (k := -(q.advance : ℤ)) (by omega) (by omega)
      have rr := right.shift (q := 4*n) (k := -(q.advance : ℤ)) (by omega) (by omega)
      have eq := ih (by omega) step ll rr
      simp only [plan, ← send_same count left right u]
      exact congrArg (List.cons q) eq

/-- Both candidate scans can use clipped inputs. Even the location of
each reset and the complete stack-edit stream are identical. -/
theorem prune_window {xs : List Token} {h : ℕ} (fit : xs.length ≤ h) (c l r : ℤ) :
    plan c l r xs = plan (clip h c) (clip (4*h) l) (clip (4*h) r) xs :=
  plan_congr fit (near_clip _ _) (near_clip _ _) (near_clip _ _)

def finish (c : ℤ) : List Packet → ℤ
  | [] => c
  | p :: ps => finish (p.next c) ps

def resets : List Packet → Bool
  | [] => false
  | p :: ps => p.shift.isNone || resets ps

theorem finish_correct (ps : List Packet) (c k : ℤ) :
    finish c ps = if resets ps then finish k ps else c + (finish k ps - k) := by
  induction ps generalizing c k with
  | nil => simp [finish, resets]
  | cons q ps ih =>
    have step := ih (q.next c) (q.next k)
    cases hx : q.shift <;> cases hr : resets ps <;>
      simp [finish, resets, Packet.next, hx, hr] at step ⊢ <;> omega

/-- The refinement table returns an absolute counter if there was a reset,
and a delta otherwise. Both cases work for arbitrarily large old counters. -/
theorem prune_pending {xs : List Token} {h : ℕ} (fit : xs.length ≤ h) (c l r : ℤ) :
    let k := clip h c
    let ps := plan k (clip (4*h) l) (clip (4*h) r) xs
    finish c (plan c l r xs) =
      if resets ps then finish k ps else c + (finish k ps - k) := by
  rw [prune_window fit c l r]
  exact finish_correct _ _ _

def trace : List Packet → List (Op Token)
  | [] => []
  | p :: ps => p.trace ++ trace ps

theorem ops_append (a b : List (Op α)) :
    pops (a ++ b) = pops a + pops b ∧ pushes (a ++ b) = pushes a + pushes b := by
  induction a with
  | nil => simp [pops, pushes]
  | cons u us ih =>
    change pops (us.append b) = pops us + pops b ∧
        pushes (us.append b) = pushes us + pushes b at ih
    cases u <;> simp only [List.cons_append, pops, pushes] <;> omega

theorem plan_sizes (xs : List Token) (c l r : ℤ) :
    pops (trace (plan c l r xs)) ≤ xs.length ∧
    pushes (trace (plan c l r xs)) ≤ 12 * xs.length := by
  induction xs generalizing c l r with
  | nil => simp [trace, plan, pops, pushes]
  | cons u xs ih =>
    let q := send c l r u
    have localBound : pops q.trace ≤ 1 ∧ pushes q.trace ≤ 12 :=
      (send_bounds c l r u).2.2
    let tail := plan (q.next c) (l-q.advance) (r-q.advance) xs
    have tailBound : pops (trace tail) ≤ xs.length ∧ pushes (trace tail) ≤ 12*xs.length :=
      ih _ _ _
    have totals := ops_append q.trace (trace tail)
    change pops (q.trace ++ trace tail) ≤ xs.length + 1 ∧
        pushes (q.trace ++ trace tail) ≤ 12 * (xs.length + 1)
    omega

/-- A table entry stores at most h deletions and 12h appended tokens.
The patch acts correctly even on the part of the stack from preceding chunks. -/
theorem prune_patch {xs : List Token} {h : ℕ} (fit : xs.length ≤ h) (c l r : ℤ)
    (stack : List Token) :
    let e := patch (trace (plan (clip h c) (clip (4*h) l) (clip (4*h) r) xs))
    e.1 ≤ h ∧ e.2.length ≤ 12*h ∧
      exec stack (trace (plan c l r xs)) = e.2 ++ stack.drop e.1 := by
  dsimp only
  rw [prune_window fit c l r]
  let cmds := trace (plan (clip h c) (clip (4*h) l) (clip (4*h) r) xs)
  have small : pops cmds ≤ xs.length ∧ pushes cmds ≤ 12 * xs.length :=
    plan_sizes _ _ _ _
  have p := patch_sizes cmds
  exact ⟨p.1.trans (small.1.trans fit),
    p.2.trans (small.2.trans (Nat.mul_le_mul_left 12 fit)), patch_apply _ _⟩

/-- Read one chunk or stop earlier at the first usable mask.
Counting the root markers needs no information about the incoming path. -/
structure Read where
  used : ℕ
  roots : ℕ
  steps : List (Op Digit)
  found : Option Mask

def digitOps : Token → List (Op Digit)
  | up => [pop]
  | down x => [push x]
  | _ => []

def rootInc : Token → ℕ
  | marker => 1
  | _ => 0

def lookup (done : Bool) : List Token → Read
  | [] => ⟨0, 0, [], none⟩
  | u :: us =>
    let r := lookup done us
    let cont : Read := ⟨r.used+1, r.roots+rootInc u, digitOps u ++ r.steps, r.found⟩
    match u with
    | hits m => if done || !(free m).isEmpty then ⟨1, 0, [], some m⟩ else cont
    | _ => cont

theorem lookup_size (done : Bool) (xs : List Token) :
    let r := lookup done xs
    r.used ≤ xs.length ∧ (r.found = none → r.used = xs.length) ∧
      (0 < xs.length → 0 < r.used) ∧ r.roots ≤ r.used ∧
      pops r.steps ≤ r.used ∧ pushes r.steps ≤ r.used := by
  induction xs with
  | nil => simp [lookup, pops, pushes]
  | cons u xs ih =>
    obtain ⟨used, full, _, roots, popB, pushB⟩ := ih
    cases u <;> simp [lookup, rootInc, digitOps, pops, pushes, used, full, roots, popB, pushB] <;>
      try (split <;> simp [pops, pushes, used, roots, popB, pushB])
    all_goals repeat' first | assumption | apply And.intro | omega

/-- Resuming a list query does not require reading the old path to prepare the key. -/
theorem read_patch (done : Bool) {xs : List Token} {h : ℕ} (fit : xs.length ≤ h)
    (path : List Digit) :
    let r := lookup done xs
    let e := patch r.steps
    e.1 ≤ h ∧ e.2.length ≤ h ∧
      exec path r.steps = e.2 ++ path.drop e.1 ∧
      (r.found = none → r.used = xs.length) ∧ (xs ≠ [] → 0 < r.used) := by
  obtain ⟨used, full, pos, _, popB, pushB⟩ := lookup_size done xs
  have p := patch_sizes (lookup done xs).steps
  exact ⟨p.1.trans (popB.trans (used.trans fit)), p.2.trans (pushB.trans (used.trans fit)),
    patch_apply _ _, full, fun ne => pos (List.length_pos_of_ne_nil ne)⟩

/-! ## A full record, independent of the chunk boundaries

The grammar includes empty bodies and concatenation. An occupied root uses
a bracket with no digit. The marker before every root position is external
to the bracket, so an empty position still has a marker. No assumptions
about sorting or depth are needed for the scan equivalences. -/
namespace Forest

inductive Body where
  | nil | endAt (m : Mask)
  | pair (a b : Body)
  | node (d : Option Digit) (a : Body)

open Body

def start : Option Digit → Token
  | none => enter
  | some x => down x

def stop : Option Digit → Token
  | none => leave
  | some _ => up

def code : Body → List Token
  | nil => []
  | endAt m => [hits m]
  | pair a b => code a ++ code b
  | node d a => start d :: (code a ++ [stop d])

def record : List Body → List Token
  | [] => []
  | a :: bs => marker :: (code a ++ record bs)

/-- The declarative mark follows only matching children. It never backs up
a counter. The offset and path test are evaluated on entry to a subtree. -/
def paint (f : ℤ → Digit) (d : ℤ) (ok : Bool) : Body → Body
  | nil => nil
  | endAt m => endAt (if ok then fun y => if y = f d then true else m y else m)
  | pair a b => pair (paint f d ok a) (paint f d ok b)
  | node none a => node none (paint f d ok a)
  | node (some x) a => node (some x) (paint f (d+1) (ok && decide (f d = x)) a)

def paintAll (f : ℤ → Digit) (target : ℤ) : List Body → List Body
  | [] => []
  | a :: bs => paint f 0 (decide (target = 0)) a :: paintAll f (target-1) bs

private theorem unstep (x : ℤ) : x+1+(-1) = x := by omega

theorem mark_body (t : Body) (f : ℤ → Digit) (d a b : ℤ) (hb : 0 ≤ b) (us : List Token) :
    mark f d a b (code t ++ us) =
      (code (paint f d (decide (a = 0 ∧ b = 0)) t) ++ (mark f d a b us).1,
        (mark f d a b us).2) := by
  induction t generalizing d b us with
  | nil => simp [code, paint]
  | endAt m => by_cases he : a = 0 ∧ b = 0 <;>
      simp [code, paint, mark, badStep, setHit, rootStep, depthStep, he]
  | pair t v hi hj => simp only [code, paint, List.append_assoc, hi d b hb, hj d b hb]
  | node x t ih =>
    cases x with
    | none =>
      simp [code, paint, start, stop, mark, badStep, setHit, rootStep, depthStep, ih d b hb]
    | some x =>
      by_cases he : b = 0 ∧ f d = x
      · obtain ⟨rfl, hx⟩ := he
        simp [code, paint, start, stop, mark, badStep, setHit, rootStep, depthStep,
          hx, unstep, ih (d+1) 0 (by omega)]
      · have pos : b+1 ≠ 0 := by omega
        have off : (decide (a = 0 ∧ b = 0) && decide (f d = x)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          by_cases hb0 : b = 0
          · exact Or.inr fun h => he ⟨hb0,h⟩
          · exact Or.inl fun h => hb0 h.2
        have off' : (decide (a = 0) && decide (b = 0) && decide (f d = x)) = false := by
          simpa using off
        simp [code, paint, start, stop, mark, badStep, setHit, rootStep, depthStep,
          he, pos, ih (d+1) (b+1) (by omega), unstep, off']
        omega

/-- At the initial marker the root index is -1. All mismatch debt is
cancelled by the matching close of the edge that incurred it. -/
theorem mark_record (roots : List Body) (f : ℤ → Digit) (target : ℤ) :
    mark f 0 (target+1) 0 (record roots) = (record (paintAll f target roots), 0) := by
  induction roots generalizing target with
  | nil => rfl
  | cons a bs ih =>
    have tail := ih (target-1)
    simp only [Int.sub_add_cancel] at tail
    simp [record, paintAll, mark, rootStep, depthStep, badStep, setHit, mark_body, tail, unstep]

/-- Select slots in the half-open rank interval, before introducing any
brackets. The bounds decrease once per *unhit* slot. -/
def choose (l r : ℤ) : List Digit → List Digit
  | [] => []
  | x :: xs =>
    let ys := choose (l-1) (r-1) xs
    if l ≤ 0 ∧ 0 < r then x :: ys else ys

def kids : List Digit → Body
  | [] => nil
  | x :: xs => pair (node (some x) (endAt (fun _ => false))) (kids xs)

theorem offer_kids (xs : List Digit) (l r : ℤ) :
    offer l r xs = (code (kids (choose l r xs))).map push := by
  induction xs generalizing l r with
  | nil => rfl
  | cons x xs ih =>
    simp only [offer, choose, ih]
    split <;> rfl

def slots : Body → ℕ
  | nil => 0
  | endAt m => (free m).length
  | pair a b => slots a + slots b
  | node _ a => slots a

def surround (d : Option Digit) (a : Body) : Body :=
  if (code a).isEmpty then nil else node d a

/-- Keep a new zero mask at each chosen child, with precisely the
ancestors of these children. Selection is independent of the scan. -/
def trim (l r : ℤ) : Body → Body
  | nil => nil
  | endAt m => kids (choose l r (free m))
  | pair a b => pair (trim l r a) (trim (l-slots a) (r-slots a) b)
  | node d a => surround d (trim l r a)

def trimAll (l r : ℤ) : List Body → List Body
  | [] => []
  | a :: bs => trim l r a :: trimAll (l-slots a) (r-slots a) bs

theorem exec_append (xs ys : List (Op α)) (s : List α) :
    exec s (xs ++ ys) = exec (exec s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [exec, ih]

theorem exec_push (xs s : List α) :
    exec s (xs.map push) = xs.reverse ++ s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [exec, ih]

structure Cursor where
  pending : ℤ
  lower : ℤ
  upper : ℤ
  stack : List Token

def step (c : Cursor) (u : Token) : Cursor :=
  let q := send c.pending c.lower c.upper u
  ⟨q.next c.pending, c.lower-q.advance, c.upper-q.advance, exec c.stack q.trace⟩

def run (c : Cursor) (xs : List Token) : Cursor := xs.foldl step c

theorem run_append (a b : List Token) (c : Cursor) :
    run c (a ++ b) = run (run c a) b := List.foldl_append step c a b

theorem run_cons (u : Token) (us : List Token) (c : Cursor) :
    run c (u :: us) = run (step c u) us := rfl

def advance : List Packet → ℕ
  | [] => 0
  | p :: ps => p.advance + advance ps

private theorem shifts (a b c : ℤ) : a - (b+c) = a-b-c := by omega

private theorem mapped (xs : List Token) : (xs.map push).isEmpty = xs.isEmpty := by
  cases xs <;> rfl

theorem cursor_plan (xs : List Token) (c : Cursor) :
    let ps := plan c.pending c.lower c.upper xs
    run c xs = ⟨finish c.pending ps, c.lower-advance ps, c.upper-advance ps,
      exec c.stack (trace ps)⟩ := by
  induction xs generalizing c with
  | nil => simp [run, finish, plan, trace, exec, advance]
  | cons u us ih =>
    simp only [run_cons, ih, plan, step, finish, advance, trace, exec_append,
      Int.natCast_add, shifts]

/-- A complete branch either commits every pending ancestor, or leaves
them all untouched. Even in the latter case rank advances past the branch. -/
def after (c : Cursor) (n : ℕ) (out : List Token) : Cursor :=
  ⟨if out.isEmpty then c.pending else 0, c.lower-n, c.upper-n, out.reverse ++ c.stack⟩

theorem after_twice (c : Cursor) (n k : ℕ) (a b : List Token) :
    after (after c n a) k b = after c (n+k) (a ++ b) := by
  cases a <;> cases b <;> simp [after, shifts, List.reverse_append]

theorem open_step (d : Option Digit) (c : Cursor) :
    step c (start d) = ⟨c.pending+1,c.lower,c.upper,start d :: c.stack⟩ := by
  cases d <;> simp [start, step, send, Packet.next, exec]

theorem close_step (d : Option Digit) (c : Cursor) :
    step c (stop d) = if c.pending = 0 then ⟨0,c.lower,c.upper,stop d :: c.stack⟩
      else ⟨c.pending-1,c.lower,c.upper,c.stack.tail⟩ := by
  cases d <;> by_cases he : c.pending = 0 <;>
    simp [stop, step, send, Packet.next, exec, he, Int.sub_eq_add_neg]

theorem wrap_step (d : Option Digit) (c : Cursor) (hc : 0 ≤ c.pending) (n : ℕ) (t : Body) :
    step (after (step c (start d)) n (code t)) (stop d) =
      after c n (code (surround d t)) := by
  rw [close_step, open_step]
  have hn : c.pending+1 ≠ 0 := by omega
  cases h : code t <;> simp [surround, h, after, code, hn, List.reverse_append]

theorem run_body (t : Body) (c : Cursor) (hc : 0 ≤ c.pending) :
    run c (code t) = after c (slots t) (code (trim c.lower c.upper t)) := by
  induction t generalizing c with
  | nil => simp [run, code, trim, slots, after]
  | endAt m =>
    change step c (hits m) = _
    simp only [step, send, offer_kids, slots, trim, exec_push, after]
    by_cases h : (code (kids (choose c.lower c.upper (free m)))).isEmpty = true <;>
      simp [Packet.next, mapped, h]
  | pair a b hi hj =>
    rw [code, run_append, hi c hc, hj, after_twice]
    · rfl
    · simp only [after]
      split <;> omega
  | node d a ih =>
    rw [code, run_cons, run_append, ih]
    · change step _ (stop d) = _
      have key := wrap_step d c hc (slots a) (trim c.lower c.upper a)
      simpa only [open_step, slots, trim] using key
    · rw [open_step]
      exact Int.add_nonneg hc (by decide)

def total : List Body → ℕ
  | [] => 0
  | a :: bs => slots a + total bs

theorem run_roots (roots : List Body) (l r : ℤ) (s : List Token) :
    run ⟨0,l,r,s⟩ (record roots) =
      ⟨0,l-total roots,r-total roots,(record (trimAll l r roots)).reverse ++ s⟩ := by
  induction roots generalizing l r s with
  | nil => simp [record, total, trimAll, run]
  | cons a bs ih =>
    have markStart : step ⟨0,l,r,s⟩ marker = ⟨0,l,r,marker :: s⟩ := by
      simp [step, send, Packet.next, exec]
    rw [record, run_cons, markStart, run_append, run_body a _ (by exact Int.le_refl 0)]
    simp [after, ih, record, trimAll, total, shifts, List.reverse_append]

/-- The exact stream from the rank scan. The stack has its top at the
head, so reversing gives the stored depth-first token order. -/
theorem prune_record (roots : List Body) (l r : ℤ) :
    let ps := plan 0 l r (record roots)
    finish 0 ps = 0 ∧ advance ps = total roots ∧
      (exec [] (trace ps)).reverse = record (trimAll l r roots) := by
  have h := run_roots roots l r []
  rw [cursor_plan] at h
  simp only [Cursor.mk.injEq, List.append_nil] at h
  exact ⟨h.1, by omega, by simp [h.2.2.2]⟩

/-- The exact result of a sequence of lookups. A chunk can begin at any
token, including a close of a node opened several chunks ago. -/
def jump (c : Cursor) (h : ℕ) (us : List Token) : Cursor :=
  let k := clip h c.pending
  let ps := plan k (clip (4*h) c.lower) (clip (4*h) c.upper) us
  let p := patch (trace ps)
  ⟨if resets ps then finish k ps else c.pending + (finish k ps - k),
    c.lower-advance ps,c.upper-advance ps,p.2 ++ c.stack.drop p.1⟩

theorem jump_eq {us : List Token} {h : ℕ} (fit : us.length ≤ h) (c : Cursor) :
    jump c h us = run c us := by
  rw [cursor_plan]
  simp only [jump, patch_apply, prune_window fit c.pending c.lower c.upper]
  rw [finish_correct _ c.pending (clip h c.pending)]

theorem jumped (chunks : List (List Token)) (h : ℕ) (c : Cursor)
    (fit : ∀ us ∈ chunks, us.length ≤ h) :
    chunks.foldl (fun z us => jump z h us) c = run c chunks.join := by
  induction chunks generalizing c with
  | nil => rfl
  | cons u us ih =>
    rw [List.foldl_cons, jump_eq (fit u (by simp)), ih, List.join_cons, run_append]
    exact fun v hv => fit v (by simp [hv])

/-- A bound valid even on malformed token streams. A mask can emit only
three tokens per slot removed from the remaining rank interval. -/
def room (l r : ℤ) : ℕ := r.toNat - l.toNat

private theorem gone (x : ℤ) : x.toNat = 0 ↔ x ≤ 0 := by
  cases x <;> simp [Int.toNat, Int.negSucc_le_zero]
  omega

theorem offer_credit (xs : List Digit) (l r : ℤ) :
    pushes (offer l r xs) + 3*room (l-xs.length) (r-xs.length) = 3*room l r := by
  induction xs generalizing l r with
  | nil => simp [offer, pushes]
  | cons x xs ih =>
    have h := ih (l-1) (r-1)
    simp only [List.length_cons, Nat.add_comm _ 1, Int.natCast_add, Int.natCast_one, shifts, offer]
    unfold room at *
    have hl := gone l
    have hr := gone r
    have shift (x : ℤ) : (x-1).toNat = x.toNat - 1 := Int.toNat_sub' x 1
    rw [shift l, shift r] at h
    split
    · simp only [pushes]
      omega
    · omega

def toll : Token → ℕ
  | hits _ => 0
  | _ => 1

def fees : List Token → ℕ
  | [] => 0
  | u :: us => toll u + fees us

theorem send_credit (u : Token) (c l r : ℤ) :
    let q := send c l r u
    pushes q.trace + 3*room (l-q.advance) (r-q.advance) ≤ toll u + 3*room l r := by
  cases u with
  | hits m => simpa only [send, toll, Nat.zero_add] using (offer_credit (free m) l r).le
  | _ => by_cases h : c = 0 <;> simp [send, h, pushes, toll]

theorem work (xs : List Token) (c l r : ℤ) :
    pushes (trace (plan c l r xs)) ≤ fees xs + 3*room l r := by
  induction xs generalizing c l r with
  | nil => simp [plan, trace, pushes]
  | cons u us ih =>
    let q := send c l r u
    have head := send_credit u c l r
    have tail := ih (q.next c) (l-q.advance) (r-q.advance)
    change pushes q.trace + 3*room (l-q.advance) (r-q.advance) ≤ toll u + 3*room l r at head
    change pushes (q.trace ++ trace (plan (q.next c) (l-q.advance) (r-q.advance) us)) ≤
      toll u + fees us + 3*room l r
    rw [(ops_append _ _).2]
    omega

def nodes : Body → ℕ
  | nil | endAt _ => 0
  | pair a b => nodes a + nodes b
  | node _ a => nodes a + 1

def count : List Body → ℕ
  | [] => 0
  | a :: bs => nodes a + count bs

theorem fees_append (xs ys : List Token) : fees (xs ++ ys) = fees xs + fees ys := by
  induction xs with
  | nil => simp [fees]
  | cons x xs ih => simp [fees, ih, Nat.add_assoc]

theorem fees_code (a : Body) : fees (code a) = 2*nodes a := by
  induction a with
  | nil | endAt _ => rfl
  | pair a b hi hj => simp only [code, fees_append, hi, hj, nodes]; omega
  | node d a ih => cases d <;> simp [fees, fees_append, code, start, stop, toll, ih, nodes] <;> omega

theorem fees_record (roots : List Body) :
    fees (record roots) = roots.length + 2*count roots := by
  induction roots with
  | nil => rfl
  | cons t ts ih => simp only [record, fees, fees_append, fees_code, toll, count, ih, List.length_cons]; omega

theorem exec_cap (xs : List (Op α)) (s : List α) :
    (exec s xs).length ≤ s.length + pushes xs := by
  induction xs generalizing s with
  | nil => simp [exec, pushes]
  | cons u us ih =>
    cases u with
    | push a => have h := ih (a::s); simp only [List.length_cons] at h; simp only [exec, pushes]; omega
    | pop => exact (ih s.tail).trans (Nat.add_le_add_right (by simp) _)

/-- Even before the last pop, every execution prefix fits in the 10t
candidate array. Branch openings with no chosen descendant are charged. -/
theorem temporary {roots : List Body} {t : ℕ} (width : roots.length = t)
    (cap : count roots ≤ 3*t) {l r : ℤ} (interval : room l r ≤ t)
    (xs ys : List (Op Token)) (cut : trace (plan 0 l r (record roots)) = xs ++ ys) :
    (exec [] xs).length ≤ 10*t := by
  have h := work (record roots) 0 l r
  rw [cut, (ops_append xs ys).2, fees_record] at h
  have e := exec_cap xs []
  simp only [List.length_nil] at e
  omega

def masks : Body → ℕ
  | nil => 0
  | endAt _ => 1
  | pair a b => masks a + masks b
  | node _ a => masks a

def height : Body → ℕ
  | nil | endAt _ => 0
  | pair a b => max (height a) (height b)
  | node _ a => height a + 1

theorem size (a : Body) : (code a).length = 2*nodes a + masks a := by
  induction a with
  | nil | endAt _ => rfl
  | pair a b hi hj =>
    simp only [code, List.length_append, hi, hj, masks, nodes]
    omega
  | node d a ih =>
    simp only [code, List.length_cons, List.length_append, List.length_nil, ih, masks, nodes]
    omega

theorem empty_size {a : Body} (h : code a = []) : nodes a = 0 ∧ masks a = 0 := by
  have s := size a
  rw [h, List.length_nil] at s
  omega

theorem kids_count (xs : List Digit) :
    masks (kids xs) = xs.length ∧ nodes (kids xs) = xs.length := by
  induction xs with
  | nil => constructor <;> rfl
  | cons _ xs ih => simp [kids, masks, nodes, ih.1, ih.2, Nat.add_comm]

theorem masks_surround (d : Option Digit) (a : Body) :
    masks (surround d a) = masks a := by
  cases h : code a with
  | nil => simp [surround, h, (empty_size h).2, masks]
  | cons x xs => simp [surround, h, masks]

theorem choose_credit (xs : List Digit) (l r : ℤ) :
    (choose l r xs).length + room (l-xs.length) (r-xs.length) = room l r := by
  have key := offer_credit xs l r
  have all (ts : List Token) : pushes (ts.map push) = ts.length := by
    induction ts <;> simp_all only [List.map_nil, List.length_nil,
      List.map_cons, pushes, List.length_cons]
  rw [offer_kids, all, size, (kids_count _).1, (kids_count _).2] at key
  omega

theorem mask_credit (a : Body) (l r : ℤ) :
    masks (trim l r a) + room (l-slots a) (r-slots a) = room l r := by
  induction a generalizing l r with
  | nil => simp [masks, slots, trim]
  | endAt m => simpa only [slots, trim, (kids_count _).1] using choose_credit (free m) l r
  | node d a ih => simpa only [slots, trim, masks_surround] using ih l r
  | pair a b hi hj =>
    simp only [slots, trim, masks, Int.natCast_add, shifts, Nat.add_assoc, hj, hi]

theorem choose_out (xs : List Digit) {l r : ℤ} (outside : r ≤ 0 ∨ (xs.length : ℤ) ≤ l) :
    choose l r xs = [] := by
  induction xs generalizing l r with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at outside
    simp only [choose, ih (l := l-1) (r := r-1) (by omega)]
    split
    · omega
    · rfl

theorem trim_out (a : Body) {l r : ℤ} (outside : r ≤ 0 ∨ (slots a : ℤ) ≤ l) :
    code (trim l r a) = [] := by
  induction a generalizing l r with
  | nil => rfl
  | endAt m => rw [trim, choose_out (free m) outside]; rfl
  | pair a b hi hj =>
    simp only [slots] at outside
    rw [trim, code, hi (by omega), hj (by omega)]
    rfl
  | node d a ih => simp [trim, surround, ih outside, code]

/-- At a cut strictly inside the slots, one node per level may be
duplicated. At an endpoint or beyond it no duplication is possible. -/
def overlap (p : ℤ) (n h : ℕ) := if 0 < p ∧ p < (n : ℤ) then h else 0

theorem split_cut (p : ℤ) (n k h g : ℕ) :
    overlap p n h + overlap (p-n) k g ≤ overlap p (n+k) (max h g) := by
  unfold overlap
  split_ifs <;> omega

theorem surround_cut (a : Body) (l p r : ℤ) (d : Option Digit) :
    nodes (surround d (trim l p a)) + nodes (surround d (trim p r a)) +
      overlap p (slots a) (height a) ≤
    nodes (trim l p a) + nodes (trim p r a) + 1 + overlap p (slots a) (height a+1) := by
  have bound (v : Body) : nodes (surround d v) ≤ nodes v + 1 := by
    unfold surround
    split <;> simp [nodes]
  have left := bound (trim l p a)
  have right := bound (trim p r a)
  unfold overlap
  split
  · omega
  · by_cases x : p ≤ 0
    · have e : nodes (surround d (trim l p a)) = 0 := by
        simp [surround, trim_out a (l := l) (Or.inl x), nodes]
      omega
    · have e : nodes (surround d (trim p r a)) = 0 := by
        simp [surround, trim_out a (l := p) (r := r) (Or.inr (by omega)), nodes]
      omega

theorem shared (a : Body) (l p r : ℤ) :
    nodes (trim l p a) + nodes (trim p r a) ≤ nodes a + masks (trim l p a) +
      masks (trim p r a) + overlap p (slots a) (height a) := by
  induction a generalizing l p r with
  | nil => simp [trim, nodes, masks]
  | endAt m => simp [trim, nodes, (kids_count _).1, (kids_count _).2]
  | node d a ih =>
    have h := surround_cut a l p r d
    have b := ih l p r
    simp only [trim, slots, height, nodes, masks_surround]
    omega
  | pair a b hi hj =>
    have h := split_cut p (slots a) (slots b) (height a) (height b)
    have x := hi l p r
    have y := hj (l-slots a) (p-slots a) (r-slots a)
    simp only [trim, slots, height, nodes, masks]
    omega

/-- Grouping the roots as siblings erases only the markers. -/
def siblings : List Body → Body
  | [] => nil
  | a :: bs => pair a (siblings bs)

theorem stats (roots : List Body) :
    nodes (siblings roots) = count roots ∧ slots (siblings roots) = total roots ∧
      (record roots).length = roots.length + 2 * count roots + masks (siblings roots) := by
  induction roots with
  | nil => constructor <;> try rfl
           exact ⟨rfl,rfl⟩
  | cons a bs ih =>
    simp only [siblings, nodes, slots, count, total, record, masks, List.length_cons,
      List.length_append, size, ih.1, ih.2.1, ih.2.2]
    exact ⟨trivial,trivial,by omega⟩

theorem forest_trim (roots : List Body) (l r : ℤ) :
    (trimAll l r roots).length = roots.length ∧
      siblings (trimAll l r roots) = trim l r (siblings roots) := by
  induction roots generalizing l r with
  | nil => exact ⟨rfl,rfl⟩
  | cons a bs ih => simp [trimAll, siblings, trim, (ih _ _).1, (ih _ _).2]

theorem trim_height (a : Body) (l r : ℤ) : height (trim l r a) ≤ height a + 1 := by
  induction a generalizing l r with
  | nil => exact Nat.zero_le _
  | endAt m =>
    have kids_height (ds : List Digit) : height (kids ds) ≤ 1 := by
      induction ds with
      | nil => exact Nat.zero_le _
      | cons _ xs ih => simp only [kids, height]; omega
    exact kids_height _
  | pair a b hi hj =>
    have x := hi l r
    have y := hj (l-slots a) (r-slots a)
    simp only [trim, height]
    omega
  | node d a ih =>
    have x := ih l r
    simp only [trim, surround]
    split <;> simp only [height] <;> omega

def pick (t : ℕ) (roots : List Body) : List Body :=
  let a := trimAll 0 t roots
  let b := trimAll t (2*(t : ℤ)) roots
  if (record a).length ≤ (record b).length then a else b

theorem masks_full (roots : List Body) (l r : ℤ) (hi : r ≤ total roots) :
    masks (siblings (trimAll l r roots)) = room l r := by
  have h := mask_credit (siblings roots) l r
  rw [(stats roots).2.1] at h
  have z : room (l-total roots) (r-total roots) = 0 := by
    simp [room, (gone _).mpr (show r-(total roots : ℤ) ≤ 0 by omega)]
  rw [z, Nat.add_zero] at h
  rw [(forest_trim roots l r).2]
  exact h

/-- The actual length comparison, including empty root markers. Both
candidates have exactly t masks. The winner fits the next 8t-token record. -/
theorem compact {roots : List Body} {t j : ℕ} (width : roots.length = t)
    (before : count roots ≤ 2*t+j) (depth : height (siblings roots) ≤ j+1)
    (enough : 2*t ≤ total roots) (phase : j < t) :
    let a := pick t roots
    a.length = t ∧ masks (siblings a) = t ∧ height (siblings a) ≤ j+2 ∧
    2 * count a ≤ 2*t + count roots + j+1 ∧ count a ≤ 2*t+j+1 ∧
    (record a).length ≤ 8*t := by
  let A := trimAll 0 t roots
  let B := trimAll t (2*(t : ℤ)) roots
  have ax : A.length = t := (forest_trim _ _ _).1.trans width
  have bx : B.length = t := (forest_trim _ _ _).1.trans width
  have am : masks (siblings A) = t := by
    rw [masks_full roots 0 t (by omega)]
    simp [room]
  have bm : masks (siblings B) = t := by
    rw [masks_full roots t (2*(t : ℤ)) (by omega)]
    have tw : 2*(t : ℤ) = ↑(2*t : ℕ) := by omega
    rw [tw, room]
    change 2*t-t=t
    omega
  have ae : siblings A = trim 0 t (siblings roots) := (forest_trim _ _ _).2
  have be : siblings B = trim t (2*(t : ℤ)) (siblings roots) := (forest_trim _ _ _).2
  have ah : height (siblings A) ≤ j+2 := by
    rw [ae]
    exact Nat.le_trans (trim_height _ _ _) (Nat.add_le_add_right depth 1)
  have bh : height (siblings B) ≤ j+2 := by
    rw [be]
    exact Nat.le_trans (trim_height _ _ _) (Nat.add_le_add_right depth 1)
  have share := shared (siblings roots) 0 t (2*(t : ℤ))
  rw [← ae, ← be, (stats A).1, (stats B).1, (stats roots).1, am, bm] at share
  have bound : overlap t (slots (siblings roots)) (height (siblings roots)) ≤ j+1 := by
    unfold overlap
    split <;> omega
  have al := (stats A).2.2
  have bl := (stats B).2.2
  let answer := pick t roots
  change answer.length = _ ∧ _
  have casesWinner : (answer = A ∧ (record A).length ≤ (record B).length) ∨
      (answer = B ∧ (record B).length ≤ (record A).length) := by
    by_cases hc : (record A).length ≤ (record B).length
    · exact Or.inl ⟨if_pos hc, hc⟩
    · exact Or.inr ⟨if_neg hc, by omega⟩
  rcases casesWinner with ⟨win, lt⟩ | ⟨win, lt⟩
  · change answer.length = _ ∧ masks (siblings answer) = _ ∧ height (siblings answer) ≤ _ ∧
      2 * count answer ≤ _ ∧ count answer ≤ _ ∧ (record answer).length ≤ _
    rw [win]
    exact ⟨ax, am, ah, by omega, by omega, by omega⟩
  · change answer.length = _ ∧ masks (siblings answer) = _ ∧ height (siblings answer) ≤ _ ∧
      2 * count answer ≤ _ ∧ count answer ≤ _ ∧ (record answer).length ≤ _
    rw [win]
    exact ⟨bx, bm, bh, by omega, by omega, by omega⟩

/-! ## Every answer from a resumable scan

The root count is one-based at a mask, and the head of the path holds its
latest digit. The declarative traversal does not use a stack of operations. -/
structure Position where
  roots : ℕ
  path : List Digit

abbrev Answer := Position × Mask

def below (p : Position) : Option Digit → Position
  | none => p
  | some x => ⟨p.roots, x :: p.path⟩

def emit (done : Bool) (p : Position) (m : Mask) : List Answer :=
  if done || !(free m).isEmpty then [(p,m)] else []

def answers (done : Bool) (p : Position) : Body → List Answer
  | nil => []
  | endAt m => emit done p m
  | pair a b => answers done p a ++ answers done p b
  | node d a => answers done (below p d) a

def expected (done : Bool) (past : ℕ) : List Body → List Answer
  | [] => []
  | a :: bs => answers done ⟨past+1,[]⟩ a ++ expected done (past+1) bs

def move (p : Position) (u : Token) : Position :=
  ⟨p.roots + rootInc u, exec p.path (digitOps u)⟩

def hit (done : Bool) (p : Position) : Token → List Answer
  | hits m => emit done p m
  | _ => []

def visit (done : Bool) (p : Position) : List Token → List Answer
  | [] => []
  | u :: us => hit done p u ++ visit done (move p u) us

theorem visit_body (a : Body) (done : Bool) (p : Position) (us : List Token) :
    visit done p (code a ++ us) = answers done p a ++ visit done p us := by
  induction a generalizing p us with
  | nil => rfl
  | endAt _ => rfl
  | pair a b hi hj => simp only [code, List.append_assoc, hi, hj, answers]
  | node d a ih =>
    have he : move p (start d) = below p d := by cases d <;> rfl
    have exit : move (below p d) (stop d) = p := by cases d <;> rfl
    have x : hit done p (start d) = [] := by cases d <;> rfl
    have y : hit done (below p d) (stop d) = [] := by cases d <;> rfl
    change hit done p (start d) ++ visit done (move p (start d))
      ((code a ++ [stop d]) ++ us) = _
    rw [x, List.nil_append, he, List.append_assoc, ih]
    change answers done (below p d) a ++ (hit done (below p d) (stop d) ++
      visit done (move (below p d) (stop d)) us) = _
    rw [y, List.nil_append, exit]
    rfl

theorem visit_record (roots : List Body) (done : Bool) (past : ℕ) :
    visit done ⟨past,[]⟩ (record roots) = expected done past roots := by
  induction roots generalizing past with
  | nil => rfl
  | cons a bs ih =>
    change visit done ⟨past+1,[]⟩ (code a ++ record bs) = _
    rw [visit_body, ih]
    rfl

def report (p : Position) : Option Mask → List Answer
  | some m => [(p,m)]
  | none => []

def resume (p : Position) (q : Read) : Position :=
  ⟨p.roots + q.roots, exec p.path q.steps⟩

theorem resume_one (p : Position) (u : Token) (q : Read) :
    resume p ⟨q.used+1, q.roots+rootInc u, digitOps u ++ q.steps, q.found⟩ =
    resume (move p u) q := by
  simp only [resume, move, exec_append]
  congr 1
  omega

theorem lookup_part (done : Bool) (p : Position) (us rest : List Token) :
    let q := lookup done us
    let v := resume p q
    visit done p (us ++ rest) =
      report v q.found ++ visit done v (us.drop q.used ++ rest) := by
  induction us generalizing p with
  | nil => rfl
  | cons u us ih =>
    let q := lookup done us
    by_cases h : ∃ m, u = hits m ∧ (done || !(free m).isEmpty) = true
    · obtain ⟨m,rfl,hm⟩ := h
      simp [lookup, hm, report, visit, hit, emit, move, resume, rootInc, digitOps, exec]
    · have skip : hit done p u = [] ∧
          lookup done (u :: us) =
            ⟨q.used+1,q.roots+rootInc u,digitOps u ++ q.steps,q.found⟩ := by
        cases u with
        | hits m =>
          have hm : ¬(done || !(free m).isEmpty) = true := fun e => h ⟨m,rfl,e⟩
          simp only [hit, emit, hm, if_false, lookup]
          exact ⟨rfl,rfl⟩
        | _ => exact ⟨rfl,rfl⟩
      simp only [skip.2, resume_one, List.cons_append, visit, skip.1, List.nil_append,
        List.drop_succ_cons]
      exact ih _

/-- The table result reports exactly the next eligible mask if one occurs
in the current chunk. Restarting on its unread suffix preserves the entire
remaining answer list, including a second mask in that very chunk. -/
theorem lookup_resume (done : Bool) (p : Position) (us rest : List Token) :
    let q := lookup done us
    let w := patch q.steps
    let v : Position := ⟨p.roots + q.roots, w.2 ++ p.path.drop w.1⟩
    visit done p (us ++ rest) =
      report v q.found ++ visit done v (us.drop q.used ++ rest) := by
  simpa only [resume, patch_apply] using lookup_part done p us rest

def nextPos (p : Position) (q : Read) : Position :=
  let w := patch q.steps
  ⟨p.roots+q.roots, w.2 ++ p.path.drop w.1⟩

theorem lookup_take (done : Bool) (p : Position) (xs : List Token) (h : ℕ) :
    let q := lookup done (xs.take h)
    visit done p xs =
      report (nextPos p q) q.found ++ visit done (nextPos p q) (xs.drop q.used) := by
  have e := lookup_resume done p (xs.take h) (xs.drop h)
  have fit := (lookup_size done (xs.take h)).1
  have key : (xs.take h).drop (lookup done (xs.take h)).used ++ xs.drop h =
      xs.drop (lookup done (xs.take h)).used := by
    rw [← List.drop_append_of_le_length fit, List.take_append_drop]
  simp only [List.take_append_drop, key] at e
  exact e

/-- Fuel is only a termination argument. A query may stop after any number
of successful masks. It need never exhaust all masks in the region. -/
def readFirst (done : Bool) (h : ℕ) (p : Position) (xs : List Token) (quota : ℕ) :
    ℕ → List Answer × ℕ
  | 0 => ([],0)
  | fuel+1 =>
    if quota = 0 ∨ xs.isEmpty then ([],0) else
    let q := lookup done (xs.take h)
    let v := nextPos p q
    let out := report v q.found
    let tail := readFirst done h v (xs.drop q.used) (quota-out.length) fuel
    (out ++ tail.1, tail.2+1)

/-- At most one paid lookup per successful mask in addition to the cost
of a full scan and one last short chunk. The executable scan reports
the same prefix as a complete traversal. -/
theorem read_bound (done : Bool) {h : ℕ} (pos : 0 < h)
    (p : Position) (xs : List Token) (quota fuel : ℕ) (enough : xs.length ≤ fuel) :
    let result := readFirst done h p xs quota fuel
    result.1 = (visit done p xs).take quota ∧
      result.2 * h ≤ xs.length + (result.1.length + 1)*h := by
  induction fuel generalizing p xs quota with
  | zero =>
    have e : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [e, readFirst, visit]
  | succ fuel ih =>
    by_cases stopNow : quota = 0 ∨ xs = []
    · rcases stopNow with eq | eq <;> simp [eq, readFirst, visit]
    let q := lookup done (xs.take h)
    let y := nextPos p q
    let out := report y q.found
    let zs := xs.drop q.used
    let tail := readFirst done h y zs (quota-out.length) fuel
    have use : q.used ≤ (xs.take h).length ∧
        (q.found = none → q.used = (xs.take h).length) ∧ (0 < (xs.take h).length → 0 < q.used) :=
      ⟨(lookup_size done _).1, (lookup_size done _).2.1, (lookup_size done _).2.2.1⟩
    have ne : xs ≠ [] := fun e => stopNow (Or.inr e)
    have large := List.length_pos_of_ne_nil ne
    rw [List.length_take] at use
    have used := use.2.2 (by omega)
    have len : zs.length = xs.length - q.used := List.length_drop _ _
    have steps := ih y zs (quota-out.length) (by omega)
    change tail.1 = _ ∧ tail.2 * h ≤ zs.length + (tail.1.length + 1)*h at steps
    have dec : visit done p xs = out ++ visit done y zs := lookup_take done p xs h
    have val : readFirst done h p xs quota (fuel+1) = (out ++ tail.1,tail.2+1) := by
      have hstop : ¬(quota = 0 ∨ xs.isEmpty) := by simpa using stopNow
      rw [readFirst, if_neg hstop]
    rw [val, dec]
    dsimp only
    constructor
    · have fits : out.length ≤ quota := by
        have nz : quota ≠ 0 := fun e => stopNow (Or.inl e)
        dsimp only [out]
        cases q.found <;> simp [report]
        omega
      rw [steps.1, List.take_append_eq_append_take, List.take_of_length_le fits]
    · rw [List.length_append, Nat.add_mul, Nat.one_mul]
      by_cases partialEnd : xs.length < h ∧ q.found = none
      · have noMore : zs = [] := List.eq_nil_of_length_eq_zero (by
          have a := use.2.1 partialEnd.2
          omega)
        have halt : tail = ([],0) := by
          dsimp only [tail]
          rw [noMore]
          cases fuel <;> simp [readFirst]
        rw [halt]
        simp [Nat.add_mul]
        omega
      · have enoughWork : h ≤ q.used + out.length*h := by
          dsimp only [out]
          cases hx : q.found with
          | none =>
            have a := use.2.1 hx
            have ge := Nat.le_of_not_gt (fun lt => partialEnd ⟨lt,hx⟩)
            omega
          | some m => simp [report]
        rw [Nat.add_assoc, Nat.add_mul]
        omega

theorem read_record (roots : List Body) (done : Bool) {h : ℕ} (pos : 0 < h) (quota : ℕ) :
    let xs := record roots
    let result := readFirst done h ⟨0,[]⟩ xs quota xs.length
    result.1 = (expected done 0 roots).take quota ∧
      result.2 * h ≤ xs.length + (result.1.length + 1)*h := by
  rw [← visit_record]
  exact read_bound done pos _ _ _ _ (Nat.le_refl _)

def delta (cost : Token → ℤ) : List Token → ℤ
  | [] => 0
  | u :: us => cost u + delta cost us

theorem mark_split (xs ys : List Token) (d a b : ℤ) (f : ℤ → Digit) :
    let u := mark f d a b xs
    let v := mark f (d+delta depthStep xs) (a+delta rootStep xs) (b+u.2) ys
    mark f d a b (xs ++ ys) = (u.1 ++ v.1, u.2 + v.2) := by
  induction xs generalizing d a b with
  | nil => simp [mark, delta]
  | cons x xs ih =>
    change mark f d a b (x :: (xs ++ ys)) = _
    simp only [mark, ih, delta, Int.add_assoc, List.cons_append]

theorem mark_shift (xs : List Token) (d a b : ℤ) (f : ℤ → Digit) (k : ℤ) :
    mark (fun i => f (d+i)) k a b xs = mark f (d+k) a b xs := by
  induction xs generalizing a b k with
  | nil => rfl
  | cons x xs ih => simp only [mark, ih, Int.add_assoc]

/-- The argument to a lookup may ignore all digits outside its window. -/
def painted (h : ℕ) (window : ℤ → ℤ → Digit) (d a b : ℤ) : List (List Token) → List Token
  | [] => []
  | xs :: ys =>
    let u := mark (window d) 0 (clip h a) (clip h b) xs
    u.1 ++ painted h window (d+delta depthStep xs) (a+delta rootStep xs) (b+u.2) ys

theorem paint_chunks (chunks : List (List Token)) {h : ℕ} (fit : ∀ us ∈ chunks, us.length ≤ h)
    {window : ℤ → ℤ → Digit} {f : ℤ → Digit}
    (agree : ∀ d i : ℤ, -(h : ℤ) ≤ i → i ≤ (h : ℤ) → f (d+i) = window d i)
    (d a b : ℤ) :
    painted h window d a b chunks = (mark f d a b chunks.join).1 := by
  induction chunks generalizing d a b with
  | nil => rfl
  | cons xs ys ih =>
    have e := mark_window (fit xs (by simp)) (agree d) a b
    rw [mark_shift, Int.add_zero] at e
    rw [painted, ← e, ih (fun v hv => fit v (by simp [hv])), List.join_cons, mark_split]

end Forest

/-! ## Unaligned fields in two adjacent words

These formulas follow WordSlices.field in packed.py. Bit numbers start
with the least significant bit. A zero-width part is skipped. At full
width the mask is the all-ones word, requiring no shift by w. -/
namespace Fields

def mask (n : ℕ) := 2^n - 1

def put (w old value offset src n : ℕ) :=
  (old &&& (mask w ^^^ (mask n <<< offset))) |||
    (((value >>> src) &&& mask n) <<< offset)

def get (old offset dst n : ℕ) := ((old >>> offset) &&& mask n) <<< dst

theorem put_bit {w offset n : ℕ} (fit : offset + n ≤ w) (old value src i : ℕ) :
    (put w old value offset src n).testBit i =
      if offset ≤ i ∧ i < offset+n then value.testBit (src+(i-offset))
      else if i < w then old.testBit i else false := by
  simp only [put, mask, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor,
    Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases start : i ≥ offset
  · by_cases used : i-offset < n
    · have hw : i < w := by omega
      have inside : i < offset+n := by omega
      simp [used, start, hw, inside]
    · have outside : ¬i < offset+n := by omega
      by_cases hw : i < w <;> simp [hw, start, used, outside]
  · have lt : i < w := by omega
    simp [start, lt]

theorem get_bit (old offset dst n i : ℕ) :
    (get old offset dst n).testBit i =
      if dst ≤ i ∧ i < dst+n then old.testBit (offset+(i-dst)) else false := by
  by_cases start : i ≥ dst
  · by_cases used : i-dst < n
    · have h : i < dst+n := by omega
      simp [get, mask, start, used, h]
    · have h : ¬i < dst+n := by omega
      simp [get, mask, start, used, h]
  · simp [get, mask, start]

theorem bounded {w x : ℕ} (h : ∀ i, w ≤ i → x.testBit i = false) : x < 2^w := by
  by_contra! big
  obtain ⟨i, hi, e⟩ := Nat.ge_two_pow_implies_high_bit_true big
  rw [h i hi] at e
  contradiction

theorem put_fit {w off n : ℕ} (fit : off+n ≤ w) (old value src : ℕ) :
    put w old value off src n < 2^w := by
  apply bounded
  intro i hi
  rw [put_bit fit]
  have h : ¬i < off+n := by omega
  simp [h, Nat.not_lt.mpr hi]

def bits (w : ℕ) (m : ℕ × ℕ) (i : ℕ) :=
  if i < w then m.1.testBit i else m.2.testBit (i-w)

def write (w s n : ℕ) (m : ℕ × ℕ) (value : ℕ) : ℕ × ℕ :=
  let a := min n (w-s)
  (put w m.1 value s 0 a, put w m.2 value 0 a (n-a))

def fetch (w s n : ℕ) (m : ℕ × ℕ) :=
  let a := min n (w-s)
  get m.1 s 0 a ||| get m.2 0 a (n-a)

theorem read_bits {w s n : ℕ} (offset : s < w) (m : ℕ × ℕ) (i : ℕ) :
    (fetch w s n m).testBit i = if i < n then bits w m (s+i) else false := by
  simp only [fetch, Nat.testBit_or, get_bit, Nat.zero_le, true_and, Nat.zero_add,
    Nat.sub_zero, bits]
  split_ifs <;> (try simp only [Bool.or_false, Bool.false_or]) <;>
    first | rfl | omega | (congr 1; omega)

theorem write_bits {w s n : ℕ} (offset : s < w) (small : n ≤ w)
    (m : ℕ × ℕ) (value : ℕ) :
    (write w s n m value).1 < 2^w ∧ (write w s n m value).2 < 2^w ∧
    ∀ i, i < 2*w → bits w (write w s n m value) i =
      if s ≤ i ∧ i < s+n then value.testBit (i-s) else bits w m i := by
  let a := min n (w-s)
  have lo : s+a ≤ w := by dsimp [a]; omega
  have hi : 0+(n-a) ≤ w := by omega
  refine ⟨put_fit lo _ _ _, put_fit hi _ _ _, ?_⟩
  intro i idx
  by_cases firstWord : i < w
  · simp only [bits, if_pos firstWord, write]
    rw [put_bit lo, if_pos firstWord, Nat.zero_add]
    split_ifs <;> first | rfl | (dsimp [a] at *; omega)
  · simp only [bits, if_neg firstWord, write]
    rw [put_bit hi, if_pos (show i-w < w by omega), Nat.zero_add, Nat.sub_zero]
    have hr : s ≤ i := by omega
    simp only [hr, Nat.zero_le, true_and]
    split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- A field read returns the written value, regardless of either old
word. The bit theorem above protects the adjacent fields. -/
theorem roundtrip {w s n : ℕ} (offset : s < w) (small : n ≤ w)
    (m : ℕ × ℕ) {v : ℕ} (fits : v < 2^n) :
    fetch w s n (write w s n m v) = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [read_bits offset]
  by_cases short : i < n
  · rw [if_pos short, (write_bits offset small m v).2.2 _ (by omega),
      if_pos (by omega), Nat.add_sub_cancel_left]
  · rw [if_neg short]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fits
      (Nat.pow_le_pow_right (by decide) (by omega)))).symm

end Fields

/-! ## The local stream invariant for the actual depth-first record

A position uses one-based root counts and a stack of digits. Its address
below is zero-based. The proof follows the chosen rank interval, without
requiring equality with the choices of the existential bit machine. -/
namespace Forest.Stream

open Body

def number (root : ℕ) : List Digit → ℕ
  | [] => root
  | d :: ds => 4 * number root ds + d.val

def addr (p : Position) : ℕ := number (p.roots - 1) p.path
def key (a : Answer) : ℕ := addr a.1
def blank : Mask := fun _ => false
def child (p : Position) (x : Digit) : Answer := (below p (some x), blank)

theorem key_child (p : Position) (x : Digit) :
    key (child p x) = 4 * addr p + x.val := rfl

def cell (t j x : ℕ) := x / 4^(t-j)

def digit (t x : ℕ) (d : ℤ) : Digit :=
  if 0 ≤ d ∧ d < t then ⟨cell t (d.toNat+1) x % 4, Nat.mod_lt _ (by decide)⟩ else 0

def prefixAt (t x : ℕ) : ℕ → ℕ
  | 0 => cell t 0 x
  | j+1 => 4 * prefixAt t x j + (digit t x j).val

theorem parent {t j : ℕ} (hj : j < t) (x : ℕ) :
    cell t j x = cell t (j+1) x / 4 := by
  unfold cell
  rw [Nat.div_div_eq_div_mul,show t-j=t-(j+1)+1 by omega,Nat.pow_succ]

theorem next_cell {t j : ℕ} (hj : j < t) (x : ℕ) :
    cell t (j+1) x = 4 * cell t j x + (digit t x j).val := by
  rw [parent hj]
  simp only [digit,if_pos (show 0 ≤ (j : ℤ) ∧ (j : ℤ) < t by omega), show (j:ℤ).toNat = j by rfl]
  omega

theorem prefix_eq (t x j : ℕ) (h : j ≤ t) : prefixAt t x j = cell t j x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [prefixAt, ih (by omega), ← next_cell (by omega)]

def changeMask (m : Mask) (d : Digit) : Mask := fun y => if y=d then true else m y

def touch (t x : ℕ) (a : Answer) : Answer :=
  let n := a.1.path.length
  (a.1, if key a = prefixAt t x n then changeMask a.2 (digit t x n) else a.2)

theorem paint_answers (a : Body) (p : Position) (t x : ℕ) :
    answers true p (paint (digit t x) p.path.length
      (decide (addr p = prefixAt t x p.path.length)) a) =
    (answers true p a).map (touch t x) := by
  induction a generalizing p with
  | nil => rfl
  | endAt m =>
    by_cases h : addr p = prefixAt t x p.path.length <;>
      simp only [paint,answers,emit,Bool.true_or,if_true,List.map_cons,List.map_nil,touch,key,
        h,Bool.false_eq_true,if_false, decide_eq_true_eq]; rfl
  | pair a b ha hb => simp only [answers, paint, List.map_append, ha, hb]
  | node d a ih =>
    cases d with
    | none => exact ih p
    | some y =>
      have e : (decide (addr p = prefixAt t x p.path.length) &&
          decide (digit t x p.path.length = y)) =
          decide (addr (below p (some y)) = prefixAt t x (below p (some y)).path.length) := by
        change _ = decide (4 * addr p + y.val = prefixAt t x (p.path.length+1))
        rw [prefixAt]
        rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
        constructor
        · rintro ⟨h,l⟩; rw [h,l]
        · intro h; exact ⟨by omega, Fin.ext (by omega)⟩
      rw [paint,e,answers,answers,← ih (below p (some y))]
      simp [below]

def frontier (roots : List Body) : List Answer := expected true 0 roots

theorem paint_expected (roots : List Body) (past t x : ℕ) :
    expected true past (paintAll (digit t x) (cell t 0 x - (past : ℤ)) roots) =
    (expected true past roots).map (touch t x) := by
  induction roots generalizing past with
  | nil => rfl
  | cons a bs ih =>
    have e : (cell t 0 x - (past : ℤ) = 0) = (addr ⟨past+1,[]⟩ = prefixAt t x 0) := by
      simp only [addr, number, prefixAt]
      apply propext
      omega
    rw [paintAll, expected, expected, List.map_append, ← ih, ← paint_answers]
    simp only [e, List.length_nil, Int.natCast_zero, show (cell t 0 x : ℤ) - past - 1 = cell t 0 x - (↑(past+1 : ℕ) : ℤ) by omega]

theorem touched (roots : List Body) (t x : ℕ) :
    frontier (paintAll (digit t x) (cell t 0 x) roots) =
    (frontier roots).map (touch t x) := by
  simpa only [Int.natCast_zero, Int.sub_zero] using paint_expected roots 0 t x

/-- The list of all unmarked children, before any rank selection. -/
def sprouts : List Answer → List Answer
  | [] => []
  | a :: as => (free a.2).map (child a.1) ++ sprouts as

theorem sprouts_append (a b : List Answer) :
    sprouts (a ++ b) = sprouts a ++ sprouts b := by
  induction a with
  | nil => rfl
  | cons a as ih => rw [List.cons_append, sprouts, sprouts, ih, List.append_assoc]

theorem sprout_mem {as : List Answer} {b : Answer} :
    b ∈ sprouts as ↔ ∃ a ∈ as, ∃ d ∈ free a.2, child a.1 d = b := by
  induction as with
  | nil => simp [sprouts]
  | cons a as ih =>
    rw [sprouts,List.mem_append,List.mem_map,ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h|⟨a',m,e⟩)
      · exact ⟨a, Or.inl rfl,h⟩
      · exact ⟨a',Or.inr m,e⟩
    · rintro ⟨a',e,h⟩
      rcases e with rfl|m
      · exact Or.inl h
      · exact Or.inr ⟨a',m,h⟩

theorem sprout_distinct (as : List Answer) (h : (as.map key).Nodup) :
    ((sprouts as).map key).Nodup := by
  induction as with
  | nil => simp [sprouts]
  | cons a as ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [sprouts, List.map_append, List.nodup_append]
    refine ⟨?_,ih h.2, List.disjoint_left.mpr ?_⟩
    · rw [List.map_map]
      have hd : (free a.2).Nodup := List.Nodup.filter _
        (show ([0,1,2,3] : List Digit).Nodup by decide)
      exact hd.map (by
        intro i j e
        simp only [Function.comp_apply,key_child] at e
        exact Fin.ext (by omega))
    · intro x e f
      rw [List.map_map, List.mem_map] at e
      obtain ⟨i,_,rfl⟩ := e
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp f
      obtain ⟨c,m,d,_,rfl⟩ := sprout_mem.mp hb
      simp only [Function.comp_apply,key_child] at eq
      exact h.1 (List.mem_map.mpr ⟨c,m,show addr c.1 = addr a.1 by omega⟩)

theorem length_answers (a : Body) (p : Position) :
    (answers true p a).length = masks a ∧
    (sprouts (answers true p a)).length = slots a := by
  induction a generalizing p with
  | nil => exact ⟨rfl,rfl⟩
  | endAt m => simp [answers, emit, masks, slots, sprouts]
  | pair a b ha hb =>
    simp only [answers,sprouts_append,List.length_append, (ha _).1,(hb _).1,
      (ha _).2,(hb _).2, masks,slots,and_self]
  | node d _ ih => exact ih (below p d)

theorem length_expected (roots : List Body) (past : ℕ) :
    (expected true past roots).length = masks (siblings roots) ∧
    (sprouts (expected true past roots)).length = total roots := by
  induction roots generalizing past with
  | nil => exact ⟨rfl,rfl⟩
  | cons a bs ih =>
    simp only [expected, sprouts_append, List.length_append, (length_answers _ _).1,
      (length_answers _ _).2, (ih _).1, (ih _).2, total,siblings,masks,and_self]

theorem chosen (l r : ℤ) (xs : List Digit) : (choose l r xs).Sublist xs := by
  induction xs generalizing l r with
  | nil => exact List.Sublist.refl _
  | cons x xs ih =>
    rw [choose]
    split
    · exact (ih _ _).cons₂ _
    · exact (ih _ _).cons _

theorem kids_answers (p : Position) (xs : List Digit) :
    answers true p (kids xs) = xs.map (child p) := by
  induction xs with
  | nil => rfl
  | cons d ds ih => simp [kids,answers,emit,ih,child]; rfl

theorem subset_trim (a : Body) (p : Position) (l r : ℤ) :
    (answers true p (trim l r a)).Sublist (sprouts (answers true p a)) := by
  induction a generalizing p l r with
  | nil => exact List.Sublist.refl _
  | endAt m =>
    simp only [trim,kids_answers,answers,emit,Bool.true_or, if_true, sprouts,List.append_nil]
    exact (chosen l r _).map _
  | pair a b ha hb =>
    rw [trim, answers, answers, sprouts_append]
    exact (ha _ _ _).append (hb _ _ _)
  | node d a ih =>
    rw [trim,surround]
    split
    · exact List.nil_sublist _
    · exact ih (below p d) l r

theorem subset_all (roots : List Body) (past : ℕ) (l r : ℤ) :
    (expected true past (trimAll l r roots)).Sublist (sprouts (expected true past roots)) := by
  induction roots generalizing past l r with
  | nil => exact List.Sublist.refl _
  | cons a bs ih =>
    rw [trimAll, expected, expected, sprouts_append]
    exact (subset_trim _ _ _ _).append (ih _ _ _)

theorem subset_pick (roots : List Body) (t : ℕ) :
    (frontier (pick t roots)).Sublist (sprouts (frontier roots)) := by
  simp only [pick]
  split <;> exact subset_all _ _ _ _

def Level (t j : ℕ) (a : Answer) : Prop :=
  a.1.path.length = j ∧ key a < t * 4^j

/-- At the final depth the implication rules out even a single
occurrence. At lesser depths only unmarked children are promised clean. -/
def Clean (t j : ℕ) (w : List ℕ) (a : Answer) : Prop :=
  ∀ y ∈ w, key a = cell t j y → j < t ∧ a.2 (digit t y j) = true

theorem fresh_child {a : Answer} {d : Digit} (lt : j < t) (clean : Clean t j w a)
    (hd : d ∈ free a.2) (y : ℕ) (hy : y ∈ w) : key (child a.1 d) ≠ cell t (j+1) y := by
  intro eq
  rw [key_child,next_cell lt] at eq
  have same : d = digit t y j := Fin.ext (by omega)
  have hit := (clean y hy (show addr a.1 = _ by omega)).2
  rw [← same] at hit
  have h := (List.mem_filter.mp hd).2
  simp [hit] at h

theorem child_data {t j : ℕ} {a : Answer} {d : Digit} {w : List ℕ}
    (lt : j < t) (level : Level t j a) (safe : Clean t j w a) (freeD : d ∈ free a.2) :
    Level t (j+1) (child a.1 d) ∧ Clean t (j+1) w (child a.1 d) := by
  have reach := level.2
  change addr a.1 < _ at reach
  refine ⟨⟨congrArg Nat.succ level.1,?_⟩,?_⟩
  · rw [key_child, Nat.pow_succ, ← Nat.mul_assoc]
    omega
  · intro y hy eq
    exact (fresh_child lt safe freeD y hy eq).elim

theorem touch_mask {t j : ℕ} {a : Answer} (hj : j < t) (lv : Level t j a) (x : ℕ) :
    (touch t x a).2 =
    if key a = cell t j x then changeMask a.2 (digit t x j) else a.2 := by
  simp only [touch,lv.1,prefix_eq t x j hj.le]

theorem touch_clean {t j : ℕ} {w : List ℕ} {a : Answer} (hj : j < t)
    (lv : Level t j a) (safe : Clean t j w a) (x : ℕ) : Clean t j (w ++ [x]) (touch t x a) := by
  intro y hy eq
  refine ⟨hj,?_⟩
  change key a = _ at eq
  rw [touch_mask hj lv]
  rcases List.mem_append.mp hy with h|h
  · have old := (safe _ h eq).2
    split
    · unfold changeMask
      split <;> simp [old]
    · exact old
  · obtain rfl := List.mem_singleton.mp h
    simp [eq,changeMask]

theorem erase_filter (m : Mask) (d : Digit) (xs : List Digit) (unique : xs.Nodup) :
    (xs.filter (fun i => !m i)).length ≤
      (xs.filter (fun i => !changeMask m d i)).length + 1 := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.nodup_cons] at unique
    by_cases e : i = d
    · subst i
      have same : xs.filter (fun y => !changeMask m d y) = xs.filter (fun y => !m y) := by
        apply List.filter_congr
        intro y hy
        have ne : y ≠ d := by rintro rfl; exact unique.1 hy
        simp [changeMask,ne]
      rw [List.filter_cons,List.filter_cons,same]
      split <;> split <;> simp
      omega
    · have cmp := ih unique.2
      have h : changeMask m d i = m i := if_neg e
      rw [List.filter_cons,List.filter_cons,h]
      split <;> simp <;> omega

theorem one_loss {t j : ℕ} (hj : j < t) (x : ℕ) (as : List Answer)
    (lv : ∀ a ∈ as, Level t j a) (nd : (as.map key).Nodup) :
    (sprouts as).length ≤ (sprouts (as.map (touch t x))).length + 1 := by
  induction as with
  | nil => simp [sprouts]
  | cons a as ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rw [List.map_cons, sprouts,sprouts, List.length_append,List.length_append,
      List.length_map,List.length_map,touch_mask hj (lv a (by simp))]
    split
    next e =>
      have sub : as.map (touch t x) = as := by
        conv => rhs; rw [← List.map_id as]
        apply List.map_congr_left
        intro b hb
        have ne : key b ≠ cell t j x := fun f => nd.1 (List.mem_map.mpr ⟨b,hb,f.trans e.symm⟩)
        exact Prod.ext rfl (by rw [touch_mask hj (lv b (by simp [hb])), if_neg ne]; rfl)
      rw [sub]
      have dec : (free a.2).length ≤ (free (changeMask a.2 (digit t x j))).length + 1 :=
        erase_filter a.2 (digit t x j) [0,1,2,3] (by decide)
      omega
    next =>
      have := ih (fun b hb => lv b (by simp [hb])) nd.2
      omega

theorem paint_size (a : Body) (f : ℤ → Digit) (d : ℤ) (ok : Bool) :
    nodes (paint f d ok a) = nodes a ∧ height (paint f d ok a) = height a := by
  induction a generalizing d ok with
  | nil => exact ⟨rfl,rfl⟩
  | endAt _ => exact ⟨rfl,rfl⟩
  | pair a b ha hb =>
    simp only [paint,nodes,height,(ha _ _).1,(hb _ _).1,(ha _ _).2,(hb _ _).2,and_self]
  | node i _ ih =>
    cases i <;> simp only [paint,nodes,height,(ih _ _).1,(ih _ _).2,and_self]

theorem paint_stats (roots : List Body) (f : ℤ → Digit) (r : ℤ) :
    (paintAll f r roots).length = roots.length ∧
    count (paintAll f r roots) = count roots ∧
    height (siblings (paintAll f r roots)) = height (siblings roots) := by
  induction roots generalizing r with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a bs ih =>
    simp only [paintAll, List.length_cons, count, siblings, height,
      (paint_size _ _ _ _).1, (paint_size _ _ _ _).2,(ih _).1,(ih _).2.1,(ih _).2.2,and_self]

structure Good (t j i : ℕ) (roots : List Body) (w : List ℕ) : Prop where
  width : roots.length = t
  bound : count roots ≤ 2*t+j
  deep : height (siblings roots) ≤ j+1
  many : (frontier roots).length = t
  unique : ((frontier roots).map key).Nodup
  remaining : 4*t ≤ total roots + i
  valid : ∀ a ∈ frontier roots, Level t j a ∧ Clean t j w a

variable {t j i : ℕ} {w : List ℕ} {roots : List Body}

def marked (t x : ℕ) (roots : List Body) :=
  paintAll (digit t x) (cell t 0 x) roots

theorem Good.mark (g : Good t j i roots w) (hj : j < t) (x : ℕ) :
    Good t j (i+1) (marked t x roots) (w ++ [x]) := by
  unfold marked
  obtain ⟨a,b,c⟩ := paint_stats roots (digit t x) (cell t 0 x)
  refine ⟨a.trans g.width, b.le.trans g.bound, c.le.trans g.deep, ?_, ?_, ?_, ?_⟩
  · rw [touched,List.length_map,g.many]
  · rw [touched,List.map_map]
    exact g.unique
  · have h := one_loss hj x (frontier roots) (fun a ha => (g.valid a ha).1) g.unique
    rw [← touched] at h
    unfold frontier at h
    rw [(length_expected _ _).2, (length_expected _ _).2] at h
    have := g.remaining
    omega
  · rw [touched]
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    have gd := g.valid b hb
    exact ⟨gd.1, touch_clean hj gd.1 gd.2 x⟩

theorem all_blank (as : List Answer) (zero : ∀ a ∈ as, a.2 = blank) :
    (sprouts as).length = 4 * as.length := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [sprouts, List.length_append,List.length_map, zero a (by simp),
      ih (fun b hb => zero b (by simp [hb])),List.length_cons]
    change 4 + _ = _
    omega

theorem Good.prune (g : Good t j t roots w) (hj : j < t) :
    Good t (j+1) 0 (pick t roots) w := by
  have enough : 2*t ≤ total roots := by have := g.remaining; omega
  obtain ⟨width,m,deep,_,bound,_⟩ := compact g.width g.bound g.deep enough hj
  have sub := subset_pick roots t
  have size : (frontier (pick t roots)).length = t := (length_expected _ _).1.trans m
  refine ⟨width,bound,deep,size, (sub.map key).nodup (sprout_distinct _ g.unique), ?_, ?_⟩
  · have blanked : ∀ a ∈ frontier (pick t roots), a.2 = blank := by
      intro a ha
      obtain ⟨_,_,_,_,rfl⟩ := sprout_mem.mp (sub.subset ha)
      rfl
    have eq := all_blank _ blanked
    rw [size] at eq
    unfold frontier at eq
    rw [(length_expected _ _).2] at eq
    omega
  · intro a ha
    obtain ⟨b,hb,d,hd,rfl⟩ := sprout_mem.mp (sub.subset ha)
    exact child_data hj (g.valid b hb).1 (g.valid b hb).2 hd

def initial (t : ℕ) := List.replicate t (node none (endAt blank))

theorem initial_data (n past : ℕ) :
    count (initial n) = n ∧ height (siblings (initial n)) ≤ 1 ∧
    total (initial n) = 4*n ∧
    (expected true past (initial n)).length = n ∧
    ((expected true past (initial n)).map key).Nodup ∧
    ∀ a ∈ expected true past (initial n),
      a.1.path.length = 0 ∧ past ≤ key a ∧ key a < past+n := by
  induction n generalizing past with
  | zero => simp [initial,count,siblings,height,total,expected]
  | succ n ih =>
    obtain ⟨c,h,s,l,u,v⟩ := ih (past+1)
    rw [show initial (n+1) = node none (endAt blank) :: initial n from List.replicate_succ _ _]
    let a : Answer := (⟨past+1,[]⟩,blank)
    have id : key a = past := rfl
    have eq : expected true past (node none (endAt blank) :: initial n) =
        a :: expected true (past+1) (initial n) := rfl
    rw [eq]
    simp only [count,c,nodes,total,slots, s, siblings, height, List.length_cons, l,
      List.map_cons, List.nodup_cons,u,id]
    refine ⟨by omega,by omega,?_,trivial,⟨?_,trivial⟩,?_⟩
    · change 4 + _ = _
      omega
    · intro mem
      obtain ⟨b,hb,he⟩ := List.mem_map.mp mem
      have := v b hb
      omega
    · intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ⟨rfl,by omega,by omega⟩
      · have := v b hb
        exact ⟨this.1,by omega,by omega⟩

theorem start_good (t : ℕ) : Good t 0 0 (initial t) [] := by
  obtain ⟨c,h,s,l,u,v⟩ := initial_data t 0
  refine ⟨List.length_replicate _ _,by omega,h,l,u,by omega,?_⟩
  intro a ha
  have z := v a ha
  exact ⟨⟨z.1,by simpa using z.2.2⟩,fun _ hm => False.elim (List.not_mem_nil _ hm)⟩

theorem Good.cap (g : Good t j i roots w) (hj : j ≤ t) :
    (record roots).length ≤ 8*t := by
  rw [(stats roots).2.2, g.width, ← (length_expected roots 0).1]
  have m := g.many
  unfold frontier at m
  have := g.bound
  omega

/-! ## From mask quotas to symbol quotas -/

def unpack (done : Bool) (xs : List Answer) : List Answer :=
  if done then xs else sprouts xs

def Eligible (done : Bool) (a : Answer) := done = true ∨ free a.2 ≠ []

theorem unpack_append (done : Bool) (xs ys : List Answer) :
    unpack done (xs ++ ys) = unpack done xs ++ unpack done ys := by
  cases done <;> simp [unpack, sprouts_append]

def Listed (done : Bool) (xs : List Answer) : Prop := ∀ a ∈ xs, Eligible done a

theorem list_append {done : Bool} {xs ys : List Answer}
    (hx : Listed done xs) (hy : Listed done ys) : Listed done (xs ++ ys) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hx a) (hy a)

theorem mask_data (p : Position) (m : Mask) (done : Bool) :
    unpack done (emit done p m) = unpack done (emit true p m) ∧
    Listed done (emit done p m) := by
  cases done
  · by_cases h : free m = [] <;> simp [unpack, emit, Listed, Eligible, sprouts, h]
  · simp [Listed,Eligible]

theorem answer_data (a : Body) (p : Position) (done : Bool) :
    unpack done (answers done p a) = unpack done (answers true p a) ∧
      Listed done (answers done p a) := by
  induction a generalizing p with
  | nil => simp [answers,Listed]
  | endAt m => exact mask_data _ _ _
  | pair a b ha hb =>
    rw [answers,answers,unpack_append,unpack_append,(ha p).1,(hb p).1]
    exact ⟨rfl,list_append (ha p).2 (hb p).2⟩
  | node d _ ih => exact ih (below p d)

theorem expected_data (roots : List Body) (past : ℕ) (done : Bool) :
    unpack done (expected done past roots) = unpack done (expected true past roots) ∧
      Listed done (expected done past roots) := by
  induction roots generalizing past with
  | nil => simp [expected,Listed]
  | cons a bs ih =>
    rw [expected,expected,unpack_append,unpack_append,(answer_data _ _ _).1,(ih _).1]
    exact ⟨rfl,list_append (answer_data _ _ _).2 (ih _).2⟩

theorem enough_masks {done : Bool} {xs : List Answer} (ok : Listed done xs) :
    xs.length ≤ (unpack done xs).length := by
  cases done with
  | true => exact Nat.le_refl _
  | false =>
    change xs.length ≤ (sprouts xs).length
    induction xs with
    | nil => exact Nat.le_refl _
    | cons a as ih =>
      have f := (ok a (by simp)).resolve_left (by decide)
      have pos : 0 < (free a.2).length := List.length_pos.mpr f
      have := ih (fun b hb => ok b (by simp [hb]))
      rw [List.length_cons,sprouts,List.length_append,List.length_map]
      omega

theorem enough_prefix {done : Bool} {xs : List Answer} (ok : Listed done xs) (n : ℕ) :
    (unpack done (xs.take n)).take n = (unpack done xs).take n := by
  by_cases h : xs.length ≤ n
  · rw [List.take_of_length_le h]
  have sub : Listed done (xs.take n) := fun a ha => ok _ ((List.take_sublist _ _).subset ha)
  have bound := enough_masks sub
  rw [List.length_take] at bound
  have goal := (List.take_append_of_le_length (l₁ := unpack done (xs.take n))
    (l₂ := unpack done (xs.drop n)) (n := n) (by omega)).symm
  rwa [← unpack_append,List.take_append_drop] at goal

def lastDepth (t j : ℕ) := min (j+1) t

theorem Good.output (g : Good t j i roots w) (hj : j ≤ t) (hi : i ≤ t) :
    let xs := unpack (decide (j=t)) (frontier roots)
    t ≤ xs.length ∧ (xs.map key).Nodup ∧
      ∀ a ∈ xs, key a < t * 4^lastDepth t j ∧ ∀ y ∈ w, key a ≠ cell t (lastDepth t j) y := by
  by_cases eq : j = t
  · subst j
    have e : lastDepth t t = t := by unfold lastDepth; omega
    simp only [unpack,decide_eq_true_eq,if_true,e]
    refine ⟨g.many.ge,g.unique,?_⟩
    intro a ha
    have da := g.valid a ha
    exact ⟨da.1.2, fun y hy eq => (Nat.lt_irrefl _) (da.2 y hy eq).1⟩
  · have lt : j < t := by omega
    have e : lastDepth t j = j+1 := by unfold lastDepth; omega
    simp only [unpack,decide_eq_true_eq,if_neg eq,e]
    refine ⟨?_,sprout_distinct _ g.unique,?_⟩
    · unfold frontier
      rw [(length_expected _ _).2]
      have := g.remaining
      omega
    intro a ha
    obtain ⟨b,hb,d,hd,rfl⟩ := sprout_mem.mp ha
    have db := g.valid b hb
    exact ⟨(child_data lt db.1 db.2 hd).1.2, fresh_child lt db.2 hd⟩

/-- Pad the suffix with zeros. During a phase append a child first.
After the last phase no child is used. -/
def pad (t j x : ℕ) := x * 4^(t-lastDepth t j)

def replies (t j : ℕ) (as : List Answer) :=
  ((unpack (decide (j=t)) as).map key).map (pad t j)

def size (t : ℕ) : ℕ := t*4^t

structure Returns (n k : ℕ) (w xs : List ℕ) : Prop where
  length : xs.length = k
  unique : xs.Nodup
  clean : ∀ x ∈ xs, x < n ∧ x ∉ w

theorem Good.prefix (g : Good t j i roots w) (hj : j ≤ t) (hi : i ≤ t) {k : ℕ}
    (hk : k ≤ t) : Returns (size t) k w ((replies t j (frontier roots)).take k) := by
  obtain ⟨enough,nd,data⟩ := g.output hj hi
  have pos : 0 < 4^(t-lastDepth t j) := Nat.pow_pos (by decide)
  have inj : Function.Injective (pad t j) := fun _ _ eq => Nat.mul_right_cancel pos eq
  refine ⟨?_,(nd.map inj).sublist (List.take_sublist _ _),?_⟩
  · rw [List.length_take,replies,List.length_map,List.length_map]
    exact min_eq_left (hk.trans enough)
  intro x hx
  have mx := (List.take_sublist _ _).subset hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
  obtain ⟨small,freeA⟩ := data _ ha
  constructor
  · have lt := Nat.mul_lt_mul_of_pos_right small pos
    rw [Nat.mul_assoc t,← Nat.pow_add,
        show lastDepth t j + (t-lastDepth t j) = t by unfold lastDepth; omega] at lt
    exact lt
  · intro mem
    exact freeA _ mem (Nat.mul_div_cancel _ pos).symm

/-- Only the first k productive masks need to be scanned. Each can
yield multiple groups, so truncate after expansion as well. -/
def query (t j h k : ℕ) (xs : List Token) : List ℕ × ℕ :=
  let r := readFirst (decide (j=t)) h ⟨0,[]⟩ xs k xs.length
  ((replies t j r.1).take k,r.2)

theorem Good.query (g : Good t j i roots w) (hj : j ≤ t) (hi : i ≤ t) {k h : ℕ}
    (hk : k ≤ t) (hh : 0 < h) :
    let q := Stream.query t j h k (record roots)
    Returns (size t) k w q.1 ∧ q.2 * h ≤ 8*t+(k+1)*h := by
  obtain ⟨same,work⟩ := read_record roots (decide (j=t)) hh k
  obtain ⟨full,ok⟩ := expected_data roots 0 (decide (j=t))
  constructor
  · simp only [Stream.query,same,replies,← List.map_take,enough_prefix ok,full]
    have result := g.prefix hj hi hk
    unfold replies frontier at result
    rw [← List.map_take,← List.map_take] at result
    exact result
  · rw [same,List.length_take] at work
    have l := g.cap hj
    have u := Nat.mul_le_mul_right h (Nat.add_le_add_right
      (min_le_left k (expected (decide (j=t)) 0 roots).length) 1)
    exact work.trans (Nat.add_le_add l u)

/-! ## The token-only transition, including the boundary update -/

def cut (h : ℕ) (xs : List Token) : ℕ → List (List Token)
  | 0 => []
  | k+1 => if xs.isEmpty then [] else xs.take h :: cut h (xs.drop h) k

def chunks (h : ℕ) (xs : List Token) := cut h xs xs.length

theorem cut_spec {h : ℕ} (hh : 0 < h) (xs : List Token) (k : ℕ) (hx : xs.length ≤ k) :
    (cut h xs k).join = xs ∧ (∀ us ∈ cut h xs k, us.length ≤ h) ∧
    (cut h xs k).length * h ≤ xs.length + h := by
  induction k generalizing xs with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero (show xs.length = 0 by omega)
    simp [e, cut]
  | succ k ih =>
    by_cases e : xs = []
    · simp [e,cut]
    have pos := List.length_pos.mpr e
    obtain ⟨join,each,cost⟩ := ih (xs.drop h) (by rw [List.length_drop]; omega)
    have non : xs.isEmpty = false := by cases xs <;> first | rfl | exact (e rfl).elim
    simp only [cut,non, Bool.false_eq_true, if_false, List.join_cons, join, List.take_append_drop,
      List.length_cons,Nat.succ_mul]
    refine ⟨trivial,?_,?_⟩
    · intro us hu
      rcases List.mem_cons.mp hu with rfl|hu
      · rw [List.length_take]
        exact min_le_left _ _
      · exact each _ hu
    · rw [List.length_drop] at cost
      by_cases big : h ≤ xs.length
      · omega
      · have empty := List.eq_nil_of_length_eq_zero
          (show (xs.drop h).length = 0 by rw [List.length_drop]; omega)
        have emptyCut : cut h [] k = [] := by cases k <;> simp [cut]
        rw [empty,emptyCut]
        simp

def ink (t h x : ℕ) (xs : List Token) : List Token :=
  painted h (fun d i => digit t x (d+i)) 0 (cell t 0 x + (1 : ℤ)) 0 (chunks h xs)

theorem ink_record {h : ℕ} (hh : 0 < h) (t x : ℕ) (roots : List Body) :
    ink t h x (record roots) = record (marked t x roots) := by
  obtain ⟨flat,fit,_⟩ := cut_spec hh (record roots) _ (Nat.le_refl _)
  unfold ink chunks marked
  rw [paint_chunks _ fit (f := digit t x) (fun _ _ _ _ => rfl),flat,mark_record]

def trial (h : ℕ) (l r : ℤ) (xs : List Token) : List Token :=
  let out := (chunks h xs).foldl (fun c us => jump c h us) (⟨0,l,r,[]⟩ : Cursor)
  out.stack.reverse

theorem trial_record {h : ℕ} (hh : 0 < h) (l r : ℤ) (roots : List Body) :
    trial h l r (record roots) = record (trimAll l r roots) := by
  obtain ⟨flat,fit,_⟩ := cut_spec hh (record roots) _ (Nat.le_refl _)
  simp only [trial,chunks,jumped _ _ _ fit,flat,run_roots,List.append_nil,List.reverse_reverse]

def shorter (h t : ℕ) (xs : List Token) : List Token :=
  let a := trial h 0 t xs
  let b := trial h t (2*(t : ℤ)) xs
  if a.length ≤ b.length then a else b

theorem shorter_record {h : ℕ} (hh : 0 < h) (t : ℕ) (roots : List Body) :
    shorter h t (record roots) = record (pick t roots) := by
  simp only [shorter,trial_record hh,pick]
  split <;> rfl

structure Machine where
  phase : ℕ
  inside : ℕ
  buf : List Token

def start (t : ℕ) : Machine := ⟨0,0,record (initial t)⟩

def update (t h : ℕ) (s : Machine) (x : ℕ) : Machine :=
  let a := ink t h x s.buf
  if s.inside + 1 < t then ⟨s.phase, s.inside+1, a⟩
  else ⟨s.phase+1,0,shorter h t a⟩

/-- One mark pass and exactly two candidate passes at a phase boundary. -/
def lookups (t h : ℕ) (s : Machine) (x : ℕ) :=
  (chunks h s.buf).length +
    if s.inside+1 < t then 0 else 2*(chunks h (ink t h x s.buf)).length

structure Ready (t : ℕ) (w : List ℕ) (s : Machine) : Prop where
  elapsed : w.length = s.phase*t + s.inside
  clock : s.inside < t
  limit : s.phase ≤ t
  data : ∃ roots, s.buf = record roots ∧ Good t s.phase s.inside roots w

variable {s : Machine} {h : ℕ}

theorem Ready.room (a : Ready t w s) (left : w.length < t*t) : s.phase < t := by
  by_contra no
  have := Nat.mul_le_mul_right t (Nat.le_of_not_lt no)
  have := a.elapsed
  omega

theorem Ready.space (a : Ready t w s) : s.buf.length ≤ 8*t := by
  obtain ⟨roots,e,g⟩ := a.data
  rw [e]
  exact g.cap a.limit

theorem Ready.advance (a : Ready t w s) (hh : 0 < h) (left : w.length < t*t) (x : ℕ) :
    Ready t (w ++ [x]) (update t h s x) := by
  obtain ⟨roots,e,g⟩ := a.data
  have hj := a.room left
  have painted := g.mark hj x
  have time := a.elapsed
  have clock := a.clock
  simp only [update,e,ink_record hh]
  split
  next ne =>
    refine ⟨?_,ne,hj.le,_,rfl,painted⟩
    simp only [List.length_append,List.length_singleton]
    omega
  next ne =>
    have eq : s.inside+1 = t := by omega
    rw [eq] at painted
    rw [shorter_record hh]
    refine ⟨?_,by simp; omega,by simp; omega,_,rfl,painted.prune hj⟩
    simp only [List.length_append,List.length_singleton,Nat.succ_mul]
    omega

/-- The marking pass reads the stored record. Bound both trials, including
the loser and any transient stack before a pending branch is popped. -/
theorem Ready.cost (a : Ready t w s) (hh : 0 < h) (left : w.length < t*t) (x : ℕ) :
    lookups t h s x * h ≤ 3*(8*t+h) ∧ (ink t h x s.buf).length ≤ 8*t ∧
    ∀ l r, Forest.room l r ≤ t → ∀ u v, trace (plan 0 l r (ink t h x s.buf)) = u ++ v →
      (exec [] u).length ≤ 10*t := by
  obtain ⟨roots,e,g⟩ := a.data
  have painted := g.mark (a.room left) x
  have bound := painted.cap a.limit
  simp only [lookups,e,ink_record hh]
  refine ⟨?_,bound,?_⟩
  · have first := (cut_spec hh (record roots) _ (Nat.le_refl _)).2.2
    have second := (cut_spec hh (record (marked t x roots)) _ (Nat.le_refl _)).2.2
    have before := g.cap a.limit
    unfold chunks
    split <;> simp only [Nat.add_mul,Nat.mul_assoc, Nat.zero_mul] <;> omega
  · intro l r lr u v uv
    have := painted.bound
    have := a.limit
    exact temporary painted.width (by omega) lr u v uv

def process (t h : ℕ) (w : List ℕ) : Machine := w.foldl (update t h) (start t)

theorem ready (ht : 0 < t) (hh : 0 < h) (w : List ℕ) (live : w.length ≤ t*t) :
    Ready t w (process t h w) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨by simp [process,start],ht,Nat.zero_le _,_,rfl,start_good t⟩
  | append_singleton w x ih =>
    simp only [List.length_append,List.length_singleton] at live
    unfold process
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact (ih (by omega)).advance hh (by omega) x

def ask (t h k : ℕ) (s : Machine) : List ℕ × ℕ := query t s.phase h k s.buf

theorem Ready.ask_ok (a : Ready t w s) (hh : 0 < h) {k : ℕ} (hk : k ≤ t) :
    Returns (size t) k w (ask t h k s).1 ∧ (ask t h k s).2 * h ≤ 8*t+(k+1)*h := by
  obtain ⟨roots,e,g⟩ := a.data
  unfold ask
  rw [e]
  exact g.query a.limit a.clock.le hk hh

theorem stream (ht : 0 < t) (hh : 0 < h) (w : List ℕ) (live : w.length ≤ t*t)
    {k : ℕ} (hk : k ≤ t) :
    let s := process t h w
    s.buf.length ≤ 8*t ∧ Returns (size t) k w (ask t h k s).1 ∧
      (ask t h k s).2 * h ≤ 8*t+(k+1)*h := by
  have a := ready ht hh w live
  exact ⟨a.space,a.ask_ok hh hk⟩

/-! ## Disjoint regions and retirement

The recursive list is an extensional description of the indexed bank.
The search for an index or live flag is not charged as a token lookup.
The directory, address arithmetic and layout are analyzed separately. -/

abbrev Slot := Option Machine

def low (z : ℕ) (w : List ℕ) := w.filter (fun y => decide (y < z))
def high (z : ℕ) (w : List ℕ) :=
  (w.filter (fun y => decide (z ≤ y))).map (fun y => y-z)

theorem split_size (z : ℕ) (w : List ℕ) :
    (low z w).length + (high z w).length = w.length := by
  unfold low high
  rw [List.length_map]
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases e : a < z
    · simp only [List.filter_cons,decide_eq_true_eq,if_pos e,if_neg (Nat.not_le.mpr e),
        List.length_cons]
      omega
    · simp only [List.filter_cons,decide_eq_true_eq,if_neg e, if_pos (Nat.le_of_not_lt e),
        List.length_cons]
      omega

def Sound (t : ℕ) (w : List ℕ) : Slot → Prop
  | none => t*t < w.length
  | some s => Ready t w s ∧ w.length ≤ t*t

def feed (t h x : ℕ) : Slot → Slot
  | none => none
  | some s => if s.phase=t then none else some (update t h s x)

def visits (t h x : ℕ) : Slot → ℕ
  | none => 0
  | some s => if s.phase=t then 0 else lookups t h s x

theorem Sound.feed_ok {a : Slot} (ok : Sound t w a) (hh : 0 < h) (x : ℕ) :
    Sound t (w ++ [x]) (feed t h x a) ∧ visits t h x a * h ≤ 3*(8*t+h) := by
  cases a with
  | none =>
    simp only [Sound, feed, visits, List.length_append,List.length_singleton,Nat.zero_mul] at *
    omega
  | some s =>
    obtain ⟨r,l⟩ := ok
    have eq := r.elapsed
    have c := r.clock
    simp only [feed,visits]
    split
    next done =>
      rw [done] at eq
      simp only [Sound,List.length_append,List.length_singleton,Nat.zero_mul]
      omega
    next more =>
      have lt := Nat.lt_of_le_of_ne r.limit more
      have le := Nat.mul_le_mul_right t lt
      rw [Nat.succ_mul] at le
      have left : w.length < t*t := by omega
      exact ⟨⟨r.advance hh left x, by rw [List.length_append,List.length_singleton]; omega⟩,
        (r.cost hh left x).1⟩

def Bank (t : ℕ) (w : List ℕ) : List Slot → Prop
  | [] => True
  | a :: as => Sound t (low (size t) w) a ∧ Bank t (high (size t) w) as

def sendTo (t h x : ℕ) : List Slot → List Slot
  | [] => []
  | a :: as => if x < size t then feed t h x a :: as
               else a :: sendTo t h (x-size t) as

def accesses (t h x : ℕ) : List Slot → ℕ
  | [] => 0
  | a :: as => if x < size t then visits t h x a
               else accesses t h (x-size t) as

variable {bs : List Slot}

theorem Bank.advance (b : Bank t w bs) (hh : 0 < h) (x : ℕ) :
    Bank t (w ++ [x]) (sendTo t h x bs) ∧ (sendTo t h x bs).length = bs.length ∧
    accesses t h x bs * h ≤ 3*(8*t+h) := by
  induction bs generalizing w x with
  | nil => simp [Bank,sendTo,accesses]
  | cons a as ih =>
    obtain ⟨head,tail⟩ := b
    rw [sendTo,accesses]
    split
    next lo =>
      have hw : low (size t) (w ++ [x]) = low (size t) w ++ [x] := by
        simp [low,List.filter_append,lo]
      have tw : high (size t) (w ++ [x]) = high (size t) w := by
        simp [high,List.filter_append,Nat.not_le.mpr lo]
      obtain ⟨u,v⟩ := head.feed_ok hh x
      rw [Bank,hw,tw]
      exact ⟨⟨u,tail⟩,rfl,v⟩
    next lo =>
      have hw : low (size t) (w ++ [x]) = low (size t) w := by
        simp [low,List.filter_append,lo]
      have tw : high (size t) (w ++ [x]) = high (size t) w ++ [x-size t] := by
        simp [high,List.filter_append,Nat.le_of_not_lt lo]
      obtain ⟨u,e,v⟩ := ih tail (x-size t)
      rw [Bank,hw,tw,List.length_cons,List.length_cons,e]
      exact ⟨⟨head,u⟩,rfl,v⟩

def bank (t h n : ℕ) (w : List ℕ) : List Slot :=
  w.foldl (fun bs x => sendTo t h x bs) (List.replicate n (some (start t)))

theorem bank_ok (ht : 0 < t) (hh : 0 < h) (n : ℕ) (w : List ℕ) :
    Bank t w (bank t h n w) ∧ (bank t h n w).length = n := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨?_,List.length_replicate _ _⟩
    change Bank t [] (List.replicate n (some (start t)))
    induction n with
    | zero => trivial
    | succ n ih =>
      rw [List.replicate_succ, Bank]
      exact ⟨⟨ready ht hh [] (Nat.zero_le _), Nat.zero_le _⟩,ih⟩
  | append_singleton w x ih =>
    obtain ⟨a,b,_⟩ := ih.1.advance hh x
    unfold bank
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact ⟨a,b.trans ih.2⟩

def live : List Slot → ℕ
  | [] => 0
  | none :: bs => live bs
  | some _ :: bs => live bs + 1

/-- This charges every retired region, regardless of repeated inputs. -/
theorem Bank.payment (b : Bank t w bs) :
    bs.length*(t*t+1) ≤ w.length + live bs*(t*t+1) := by
  induction bs generalizing w with
  | nil => simp
  | cons a as ih =>
    obtain ⟨ok,tail⟩ := b
    have := ih tail
    have split := split_size (size t) w
    rw [List.length_cons,Nat.succ_mul]
    cases a with
    | none =>
      rw [live]
      unfold Sound at ok
      omega
    | some s =>
      rw [live,Nat.succ_mul]
      omega

theorem join_lists {z m n r : ℕ} {xs ys : List ℕ}
    (a : Returns z n (low z w) xs) (b : Returns m r (high z w) ys) :
    Returns (m+z) (n+r) w (xs ++ ys.map (fun u => u+z)) := by
  have split : xs.Disjoint (ys.map (fun u => u+z)) := by
    apply List.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hy
    have := (a.clean _ hx).1
    omega
  refine ⟨by rw [List.length_append,List.length_map,a.length,b.length],
    a.unique.append (b.unique.map (by intro i j e; exact Nat.add_right_cancel e)) split,?_⟩
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · obtain ⟨lo,absent⟩ := a.clean _ h
    exact ⟨by omega,fun inc => absent (List.mem_filter.mpr ⟨inc,decide_eq_true lo⟩)⟩
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    obtain ⟨lo,absent⟩ := b.clean _ hu
    refine ⟨by omega,fun inc => absent ?_⟩
    exact List.mem_map.mpr ⟨u+z,List.mem_filter.mpr ⟨inc,decide_eq_true (by omega)⟩,
      Nat.add_sub_cancel _ _⟩

/-- A retired slot is skipped. The second projection counts read lookups.
The offsets model adding the selected region index times its size. -/
def collect (t h k : ℕ) : List Slot → List ℕ × ℕ
  | [] => ([],0)
  | none :: as =>
    let tail := collect t h k as
    (tail.1.map (fun y => y + size t), tail.2)
  | some s :: as =>
    let front := ask t h (min k t) s
    if k ≤ t then front else
      let tail := collect t h (k-t) as
      (front.1 ++ tail.1.map (fun y => y + size t),front.2+tail.2)

theorem empty_result (n : ℕ) (w : List ℕ) : Returns n 0 w [] :=
  ⟨rfl,List.nodup_nil,fun _ ha => (List.not_mem_nil _ ha).elim⟩

theorem Bank.collect_ok (b : Bank t w bs) (ht : 0 < t) (hh : 0 < h) {k : ℕ}
    (hk : k ≤ live bs*t) :
    let q := collect t h k bs
    Returns (bs.length * size t) k w q.1 ∧ q.2 * h ≤ 8*t + k*(8+2*h) := by
  induction bs generalizing w k with
  | nil =>
    have z : k=0 := Nat.eq_zero_of_le_zero (by simpa [live] using hk)
    subst k
    exact ⟨empty_result _ _,by simp [collect]⟩
  | cons a as ih =>
    obtain ⟨head,tail⟩ := b
    simp only [List.length_cons,Nat.succ_mul as.length]
    cases a with
    | none =>
      obtain ⟨res,time⟩ := ih tail (show k ≤ live as*t from hk)
      have r := join_lists (empty_result (size t) (low (size t) w)) res
      rw [Nat.zero_add] at r
      exact ⟨r,time⟩
    | some s =>
      obtain ⟨cert,_⟩ := head
      rw [live,Nat.succ_mul] at hk
      by_cases small : k ≤ t
      · obtain ⟨res,time⟩ := cert.ask_ok hh small
        have r := join_lists res (empty_result (as.length*size t) (high (size t) w))
        simp only [collect,min_eq_left small,if_pos small]
        refine ⟨by simpa using r,?_⟩
        by_cases zero : k = 0
        · subst k
          have run : ∀ fuel, (readFirst (decide (s.phase=t)) h ⟨0,[]⟩ s.buf 0 fuel).2 = 0 := by
            intro fuel
            cases fuel <;> simp [readFirst]
          simp only [ask,query,run,Nat.zero_mul,Nat.add_zero,Nat.zero_le]
        · have lo := Nat.mul_le_mul_right h (show 1 ≤ k by omega)
          rw [Nat.one_mul] at lo
          rw [Nat.succ_mul k] at time
          rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm k 2,Nat.mul_assoc 2]
          omega
      · obtain ⟨res,time⟩ := cert.ask_ok hh (Nat.le_refl t)
        obtain ⟨out,cost⟩ := ih tail (show k-t ≤ live as*t by omega)
        have r := join_lists res out
        rw [Nat.add_sub_of_le (show t ≤ k by omega)] at r
        simp only [collect,min_eq_right (show t ≤ k by omega),if_neg small]
        refine ⟨r,?_⟩
        rw [Nat.add_mul]
        have lo := Nat.mul_le_mul_right h ht
        rw [Nat.one_mul] at lo
        rw [Nat.succ_mul t] at time
        have bound : 8*t + (t*h+h) ≤ t*(8+2*h) := by
          rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm t 2,Nat.mul_assoc 2]
          omega
        have sum : t*(8+2*h)+(k-t)*(8+2*h) = k*(8+2*h) := by
          rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
        omega

/-- One missing symbol at every prefix through the advertised capacity,
even if the stream contains integers outside the monitored range. -/
theorem single (ht : 0 < t) (hh : 0 < h) {n m : ℕ} (hn : 0 < n)
    (fits : n*size t ≤ m) (w : List ℕ) (length : w.length ≤ n*(t*t)) :
    let q := collect t h 1 (bank t h n w)
    Returns m 1 w q.1 ∧ q.2*h ≤ 8*t+(8+2*h) := by
  obtain ⟨b,e⟩ := bank_ok ht hh n w
  have bound := b.payment
  rw [e, Nat.mul_add,Nat.mul_one] at bound
  have pos : 0 < live (bank t h n w) := by
    by_contra no
    rw [show live (bank t h n w) = 0 by omega,Nat.zero_mul] at bound
    omega
  obtain ⟨res,cost⟩ := b.collect_ok ht hh (show 1 ≤ _ from Nat.mul_pos pos ht)
  rw [e] at res
  rw [Nat.one_mul] at cost
  exact ⟨⟨res.length,res.unique,fun x hx => ⟨(res.clean x hx).1.trans_le fits,
    (res.clean x hx).2⟩⟩,cost⟩

def block (a u : ℕ) := (List.range a).map (fun i => a*u+i)

def expand (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | u :: us => block a u ++ expand a us

theorem block_div {a x u : ℕ} (pos : 0 < a) (hx : x ∈ block a u) : x/a = u := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  rw [Nat.mul_add_div pos,Nat.div_eq_of_lt (List.mem_range.mp hi),Nat.add_zero]

theorem expand_div {a x : ℕ} {us : List ℕ} (pos : 0 < a) (hx : x ∈ expand a us) :
    x/a ∈ us := by
  induction us with
  | nil => exact (List.not_mem_nil _ hx).elim
  | cons u us ih =>
    rw [expand,List.mem_append] at hx
    exact List.mem_cons.mpr (hx.imp (block_div pos) ih)

theorem expand_count {a : ℕ} {us : List ℕ} (pos : 0 < a) (ok : us.Nodup) :
    (expand a us).length = us.length*a ∧ (expand a us).Nodup := by
  induction us with
  | nil => simp [expand]
  | cons u us ih =>
    rw [List.nodup_cons] at ok
    obtain ⟨e,nd⟩ := ih ok.2
    rw [expand,List.length_append,e,List.length_cons,Nat.succ_mul]
    refine ⟨by rw [block,List.length_map,List.length_range,Nat.add_comm], ?_⟩
    refine List.Nodup.append ((List.nodup_range a).map ?_) nd (List.disjoint_left.mpr ?_)
    · exact fun _ _ h => Nat.add_left_cancel h
    · intro i hi hy
      have mem := expand_div pos hy
      rw [block_div pos hi] at mem
      exact ok.1 mem

theorem Returns.expand_ok {a b m k r : ℕ} {us : List ℕ}
    (got : Returns b r (w.map (fun x => x/a)) us) (pos : 0 < a) (fits : b*a ≤ m)
    (quota : k ≤ r*a) : Returns m k w ((expand a us).take k) := by
  obtain ⟨len,nd⟩ := expand_count pos got.unique
  refine ⟨by rw [List.length_take,len,got.length,min_eq_left quota],
    nd.sublist (List.take_sublist _ _),?_⟩
  intro x hx
  obtain ⟨lo,miss⟩ := got.clean _ (expand_div pos ((List.take_sublist _ _).subset hx))
  exact ⟨((Nat.div_lt_iff_lt_mul pos).mp lo).trans_le fits,
    fun h => miss (List.mem_map.mpr ⟨x,h,rfl⟩)⟩

/-- Request just enough groups. Group a*u,...,a*u+a-1 corresponds to
the quotient u. The result may end in the middle of its last group. -/
def many (t h n a k : ℕ) (w : List ℕ) : List ℕ × ℕ :=
  let groups := collect t h ((k-1)/a+1) (bank t h (2*n) (w.map (fun x => x/a)))
  ((expand a groups.1).take k,groups.2)

theorem lists (ht : 0 < t) (hh : 0 < h) {n m a k : ℕ} (ha : 0 < a) (hk : 0 < k)
    (fits : (2*n)*size t*a ≤ m) (quota : k ≤ n*t*a)
    (w : List ℕ) (length : w.length ≤ n*(t*t)) :
    Returns m k w (many t h n a k w).1 ∧
      (many t h n a k w).2*h ≤ 8*t + ((k-1)/a+1)*(8+2*h) := by
  obtain ⟨b,e⟩ := bank_ok ht hh (2*n) (w.map (fun x => x/a))
  have bill := b.payment
  rw [List.length_map,e,Nat.mul_assoc 2 n (t*t+1), Nat.mul_add n, Nat.mul_one] at bill
  have count : n ≤ live (bank t h (2*n) (w.map (fun x => x/a))) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < t*t+1 by omega)
    rw [Nat.mul_add n,Nat.mul_one]
    omega
  have fit : (k-1)/a+1 ≤ n*t := (Nat.div_lt_iff_lt_mul ha).mpr (by omega)
  have cover : k ≤ ((k-1)/a+1)*a := by
    have r := Nat.mod_lt (k-1) ha
    have d := Nat.div_add_mod (k-1) a
    rw [Nat.succ_mul,Nat.mul_comm ((k-1)/a) a]
    omega
  obtain ⟨chosen,time⟩ := b.collect_ok ht hh (fit.trans (Nat.mul_le_mul_right t count))
  rw [e] at chosen
  exact ⟨chosen.expand_ok ha fits cover,time⟩

namespace Codec

/-- Low event first, with the codes of packed.py. -/
def maskCode (m : Mask) : ℕ := (m 0).toNat + 2*(m 1).toNat + 4*(m 2).toNat + 8*(m 3).toNat
def readMask (n : ℕ) : Mask := fun d => decide (n / 2^d.val % 2 = 1)

theorem mask_round (m : Mask) : readMask (maskCode m) = m := by
  funext i
  have bit : ∀ d : Digit, d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by decide
  unfold readMask maskCode
  rcases bit i with rfl|rfl|rfl|rfl <;>
    cases m 0 <;> cases m 1 <;> cases m 2 <;> cases m 3 <;> rfl

def tag : Token → ℕ
  | marker => 0
  | enter => 1
  | leave => 2
  | up => 3
  | down d => 4 + d.val
  | hits m => 8 + maskCode m

def parse (n : ℕ) : Token :=
  if n=0 then marker else if n=1 then enter else if n=2 then leave else
  if n=3 then up else if n<8 then down ⟨n%4,Nat.mod_lt _ (by decide)⟩
  else hits (readMask (n-8))

theorem tag_size (u : Token) : tag u < 2^5 := by
  cases u with
  | down d => simp [tag]; omega
  | hits m =>
    have := Bool.toNat_le (m 0)
    have := Bool.toNat_le (m 1)
    have := Bool.toNat_le (m 2)
    have := Bool.toNat_le (m 3)
    change 8 + ((m 0).toNat + 2*(m 1).toNat + 4*(m 2).toNat + 8*(m 3).toNat) < 32
    omega
  | _ => decide

theorem tag_round (u : Token) : parse (tag u) = u := by
  cases u with
  | down d =>
    have h : ∀ x : Digit, x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by decide
    rcases h d with rfl|rfl|rfl|rfl <;> rfl
  | hits m =>
    simp only [tag,parse,if_neg (show 8 + maskCode m ≠ 0 by omega),
      if_neg (show 8 + maskCode m ≠ 1 by omega),if_neg (show 8 + maskCode m ≠ 2 by omega),
      if_neg (show 8 + maskCode m ≠ 3 by omega),if_neg (show ¬8 + maskCode m < 8 by omega),
      Nat.add_sub_cancel_left,mask_round]
  | _ => rfl

def cat (bits l u : ℕ) := l + 2^bits*u

theorem fit {p q l u : ℕ} (a : l < 2^p) (b : u < 2^q) : cat p l u < 2^(p+q) := by
  have cap := Nat.mul_le_mul_left (2^p) b
  rw [Nat.mul_succ] at cap
  rw [cat,Nat.pow_add,Nat.add_comm]
  exact (Nat.add_lt_add_left a _).trans_le cap

theorem low_cat {p l : ℕ} (a : l < 2^p) (u : ℕ) : cat p l u % 2^p = l := by
  rw [cat,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a]

theorem high_cat {p l : ℕ} (a : l < 2^p) (u : ℕ) : cat p l u / 2^p = u := by
  rw [cat,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),Nat.div_eq_of_lt a,Nat.zero_add]

def pack : List Token → ℕ
  | [] => 0
  | u :: us => cat 5 (tag u) (pack us)

def tokens (m : ℕ) : ℕ → List Token
  | 0 => []
  | n+1 => parse (m % 2^5) :: tokens (m / 2^5) n

theorem pack_bound (xs : List Token) : pack xs < 2^(5*xs.length) := by
  induction xs with
  | nil => decide
  | cons u us ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact fit (tag_size u) ih

theorem pack_round (xs : List Token) : tokens (pack xs) xs.length = xs := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    rw [List.length_cons,tokens,pack,low_cat (tag_size u),high_cat (tag_size u),tag_round,ih]

/-- Fold the two counters into the actual arrival count. Field widths
c,l can be chosen as the bit lengths of t^2 and 8t respectively. -/
def tick (t : ℕ) (s : Machine) := s.inside + t*s.phase

def store (t c l : ℕ) (s : Machine) :=
  cat c (tick t s) (cat l s.buf.length (pack s.buf))

def fetch (t c l v : ℕ) : Machine :=
  let n := v % 2^c
  let u := v / 2^c
  ⟨n/t,n%t,tokens (u / 2^l) (u % 2^l)⟩

structure Widths (t c l : ℕ) : Prop where
  ticks : t*t < 2^c
  lengths : 8*t < 2^l

variable {c l : ℕ}

theorem local_code (widths : Widths t c l) (r : Ready t w s) (live : w.length ≤ t*t) :
    store t c l s < 2^(c+(l+40*t)) ∧ fetch t c l (store t c l s) = s := by
  have time : tick t s = w.length := by rw [tick, r.elapsed,Nat.mul_comm t,Nat.add_comm]
  have a : tick t s < 2^c := time ▸ live.trans_lt widths.ticks
  have b := r.space.trans_lt widths.lengths
  have d : pack s.buf < 2^(40*t) :=
    (pack_bound _).trans_le (Nat.pow_le_pow_right (by decide) (by have := r.space; omega))
  refine ⟨fit a (fit b d),?_⟩
  have pos : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) r.clock
  simp only [store,fetch,low_cat a, high_cat a,low_cat b,high_cat b,pack_round]
  simp only [tick,
    Nat.add_mul_div_left _ _ pos,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt r.clock,Nat.div_eq_of_lt r.clock,Nat.zero_add]

variable {c l : ℕ} {bs : List Slot}

/-- One live bit per slot. The directory can keep those bits separately.
All widths, the number of slots and the universe are public parameters. -/
def stride (t c l : ℕ) := 1+(c+(l+40*t))

def putSlot (t c l : ℕ) : Slot → ℕ
  | none => 0
  | some s => cat 1 1 (store t c l s)

def getSlot (t c l u : ℕ) : Slot :=
  if u%2^1=0 then none else some (fetch t c l (u/2^1))

theorem slot_code {a : Slot} (widths : Widths t c l) (ok : Sound t w a) :
    putSlot t c l a < 2^stride t c l ∧ getSlot t c l (putSlot t c l a) = a := by
  cases a with
  | none => exact ⟨Nat.pow_pos (by decide),rfl⟩
  | some s =>
    obtain ⟨lt,eq⟩ := local_code widths ok.1 ok.2
    have one : 1 < 2^1 := by decide
    refine ⟨fit one lt,?_⟩
    rw [getSlot,putSlot,low_cat one,if_neg (by decide), high_cat one,eq]

def save (t c l : ℕ) : List Slot → ℕ
  | [] => 0
  | a :: as => cat (stride t c l) (putSlot t c l a) (save t c l as)

def load (t c l u : ℕ) : ℕ → List Slot
  | 0 => []
  | n+1 =>
    let p := stride t c l
    getSlot t c l (u%2^p) :: load t c l (u/2^p) n

theorem bank_code (widths : Widths t c l) (ok : Bank t w bs) :
    save t c l bs < 2^(bs.length*stride t c l) ∧ load t c l (save t c l bs) bs.length = bs := by
  induction bs generalizing w with
  | nil => simp [save,load]
  | cons a as ih =>
    obtain ⟨head,tail⟩ := ok
    obtain ⟨b,e⟩ := slot_code widths head
    obtain ⟨u,v⟩ := ih tail
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm _ (stride t c l)]
    refine ⟨fit b u,?_⟩
    simp only [save,load,low_cat b,high_cat b,e,v]

/-- Extract and replace only the indexed field of p bits. -/
def replaceAt (p i : ℕ) (f : ℕ → ℕ) (u : ℕ) :=
  let part := u / 2^(i*p)
  cat (i*p) (u % 2^(i*p)) (cat p (f (part % 2^p)) (part / 2^p))

theorem replace_head {p a : ℕ} (ha : a < 2^p) (f : ℕ → ℕ) (u : ℕ) :
    replaceAt p 0 f (cat p a u) = cat p (f a) u := by
  simp only [replaceAt,Nat.zero_mul,Nat.pow_zero,Nat.div_one,Nat.mod_one,low_cat ha,high_cat ha]
  simp [cat]

theorem replace_tail {p a : ℕ} (ha : a < 2^p) (f : ℕ → ℕ) (u i : ℕ) :
    replaceAt p (i+1) f (cat p a u) = cat p a (replaceAt p i f u) := by
  have e : 2^((i+1)*p) = 2^p * 2^(i*p) := by
    rw [Nat.succ_mul,Nat.add_comm,Nat.pow_add]
  simp only [replaceAt,cat] at *
  rw [e,Nat.mod_mul,← Nat.div_div_eq_div_mul,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,
    Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),Nat.div_eq_of_lt ha,Nat.zero_add,
    Nat.add_assoc, Nat.mul_assoc, ← Nat.mul_add]

def writeOne (t h c l x : ℕ) (u : ℕ) : ℕ :=
  putSlot t c l (feed t h x (getSlot t c l u))

def step (t h c l n : ℕ) (u x : ℕ) :=
  if x < n * size t then
    replaceAt (stride t c l) (x / size t) (writeOne t h c l (x % size t)) u
  else u

theorem replace_one (widths : Widths t c l) (ht : 0 < t) (ok : Bank t w bs) (x h : ℕ) :
    step t h c l bs.length (save t c l bs) x = save t c l (sendTo t h x bs) := by
  have nz : 0 < size t := Nat.mul_pos ht (Nat.pow_pos (by decide))
  induction bs generalizing w x with
  | nil => simp [step,sendTo]
  | cons a as ih =>
    obtain ⟨head,tail⟩ := ok
    obtain ⟨b,e⟩ := slot_code widths head
    rw [step,List.length_cons,Nat.succ_mul,save,sendTo]
    by_cases small : x < size t
    · rw [if_pos (by omega),if_pos small,Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small,
        replace_head b, writeOne, e,save]
    · rw [if_neg small,save,← ih tail]
      have z : x / size t = (x-size t) / size t + 1 := by
        rw [← Nat.add_div_right _ nz,Nat.sub_add_cancel (by omega)]
      have u : x % size t = (x-size t) % size t := by
        rw [← Nat.add_mod_right (x-size t),Nat.sub_add_cancel (by omega)]
      rw [step,z,u,replace_tail b]
      split <;> split <;> first | rfl | omega

def run (t h c l n : ℕ) (w : List ℕ) :=
  w.foldl (step t h c l n) (save t c l (List.replicate n (some (start t))))

/-- A single integer for the entire bank. Arbitrary length is allowed.
The bit bound omits the auxiliary directory and temporary workspace. -/
theorem packed (widths : Widths t c l) (ht : 0 < t) (hh : 0 < h) (n : ℕ) (w : List ℕ) :
    run t h c l n w < 2^(n*stride t c l) ∧ load t c l (run t h c l n w) n = bank t h n w := by
  have eq : run t h c l n w = save t c l (bank t h n w) := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w x ih =>
      have b := bank_ok ht hh n w
      have upd := replace_one widths ht b.1 x h
      rw [b.2] at upd
      unfold run bank at *
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,ih,upd]
  obtain ⟨ok,len⟩ := bank_ok ht hh n w
  have out := bank_code widths ok
  rw [len,← eq] at out
  exact out


theorem two_power (n : ℕ) : n < 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

/-- A uniform linear bound, allowing wider counters than necessary. -/
theorem linear_widths (t : ℕ) : Widths t (2*t) (t+3) := by
  constructor
  · rw [Nat.mul_comm 2 t,Nat.pow_mul]
    rw [Nat.pow_two]
    exact (Nat.mul_le_mul_right t (two_power t).le).trans_lt
      (Nat.mul_lt_mul_of_pos_left (two_power t) (Nat.pow_pos (by decide)))
  · rw [Nat.pow_add,Nat.mul_comm 8]
    exact Nat.mul_lt_mul_of_pos_right (two_power t) (show 0 < 8 by decide)

/-- A word of at most 47nt bits suffices for the logical bank at any
prefix, including after retirement. This is a storage bound. The local
scans and the directory are needed for fast implementation. -/
theorem encoded_single (ht : 0 < t) (hh : 0 < h) {n m : ℕ} (hn : 0 < n)
    (fits : n*size t ≤ m) (w : List ℕ) (length : w.length ≤ n*(t*t)) :
    let v := run t h (2*t) (t+3) n w
    let q := collect t h 1 (load t (2*t) (t+3) v n)
    v < 2^(n*(47*t)) ∧ Returns m 1 w q.1 ∧ q.2*h ≤ 8*t+(8+2*h) := by
  obtain ⟨lt,ok⟩ := packed (linear_widths t) ht hh n w
  simp only [ok]
  refine ⟨lt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left n ?_)),
    single ht hh hn fits w length⟩
  unfold stride
  omega

end Codec

end Forest.Stream

end MissingItems.Scans
