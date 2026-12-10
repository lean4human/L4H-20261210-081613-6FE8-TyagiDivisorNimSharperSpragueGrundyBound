import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Finset.PImage
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.WellFounded

abbrev TyagiDivisorNim.Position := Multiset ℕ

def TyagiDivisorNim.Positive (P : TyagiDivisorNim.Position) : Prop :=
  ∀ h ∈ P, 0 < h

def TyagiDivisorNim.dividesAll (d : ℕ) (P : TyagiDivisorNim.Position) : Prop :=
  ∀ h ∈ P, d ∣ h

/-- Erase one occurrence of the heap and retain a positive remainder. -/
def TyagiDivisorNim.successor (P : TyagiDivisorNim.Position) (h d : ℕ) :
    TyagiDivisorNim.Position :=
  P.erase h + if h - d = 0 then 0 else {h - d}

def TyagiDivisorNim.legal (P : TyagiDivisorNim.Position) (h d : ℕ) : Prop :=
  0 < d ∧ d ≤ h ∧ TyagiDivisorNim.dividesAll d (P.erase h)

noncomputable def TyagiDivisorNim.moves (P : TyagiDivisorNim.Position) :
    Finset TyagiDivisorNim.Position := by
  classical
  exact P.toFinset.biUnion (fun h =>
    ((Finset.Icc 1 h).filter (fun d => TyagiDivisorNim.legal P h d)).image
      (TyagiDivisorNim.successor P h))

private theorem TyagiDivisorNim.successor_sum_lt (P : TyagiDivisorNim.Position) {h d : ℕ}
    (hd : TyagiDivisorNim.legal P h d) (hh : h ∈ P) :
    (TyagiDivisorNim.successor P h d).sum < P.sum := by
  have hs : h + (P.erase h).sum = P.sum := by
    simpa using (Multiset.sum_map_erase (f := id) hh)
  have hpos : 0 < h := lt_of_lt_of_le hd.1 hd.2.1
  have hdpos := hd.1
  have hdle := hd.2.1
  by_cases hz : h - d = 0
  · simp only [TyagiDivisorNim.successor, hz, if_true, Multiset.sum_add, Multiset.sum_zero]
    omega
  · simp only [TyagiDivisorNim.successor, hz, if_false, Multiset.sum_add, Multiset.sum_singleton]
    omega

private theorem TyagiDivisorNim.missing_nonempty (s : Finset ℕ) :
    (Finset.range (s.card + 1) \ s).Nonempty := by
  apply Finset.sdiff_nonempty.mpr
  intro h
  have := Finset.card_le_card h
  simp only [Finset.card_range] at this
  omega

/-- The smallest natural number absent from a finite set. -/
def TyagiDivisorNim.mex (s : Finset ℕ) : ℕ :=
  (Finset.range (s.card + 1) \ s).min' (TyagiDivisorNim.missing_nonempty s)

/-- The Sprague–Grundy value, by recursion on the total number of stones. -/
noncomputable def TyagiDivisorNim.grundy : TyagiDivisorNim.Position → ℕ :=
  (measure Multiset.sum).wf.fix
    (fun P rec =>
      TyagiDivisorNim.mex ((TyagiDivisorNim.moves P).attach.image (fun q =>
        rec q.1 (by
          have hq : q.1 ∈ TyagiDivisorNim.moves P := q.2
          simp only [TyagiDivisorNim.moves, Finset.mem_biUnion, Finset.mem_image,
            Finset.mem_filter] at hq
          rcases hq with ⟨h, hh, d, hd, hsucc⟩
          rw [← hsucc]
          exact TyagiDivisorNim.successor_sum_lt P hd.2 (Multiset.mem_toFinset.mp hh)))))

/-- Tyagi's conjecture with a smallest heap witnessed by a member of the board. -/
def wishpool_target_prop : Prop :=
  ∀ P : TyagiDivisorNim.Position, TyagiDivisorNim.Positive P → P ≠ 0 →
    ∀ m ∈ P, (∀ h ∈ P, m ≤ h) → TyagiDivisorNim.grundy P ≤ 2 * m
