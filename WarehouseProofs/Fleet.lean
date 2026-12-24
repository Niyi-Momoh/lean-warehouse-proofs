/-!
# A verified fleet checker

`checkStep` is a program that accepts or rejects one tick of robot movement.
`checkStep_iff` proves that it accepts exactly the steps allowed by the specification,
and `checkRun_safe` proves that an accepted run never puts two robots in one cell.
-/

namespace Fleet

abbrev Cell := Nat × Nat

/-- Positions of `n` robots. Every robot has a position by construction. -/
abbrev State (n : Nat) := Fin n → Cell

/-- Manhattan distance; the two truncated subtractions cover both directions. -/
def dist (a b : Cell) : Nat :=
  (a.1 - b.1) + (b.1 - a.1) + ((a.2 - b.2) + (b.2 - a.2))

/-- No two different robots share a cell. -/
def Safe {n : Nat} (s : State n) : Prop :=
  ∀ i j, s i = s j → i = j

/-- The specification of one tick. -/
structure ValidStep {n : Nat} (free : Cell → Bool) (s t : State n) : Prop where
  onFloor : ∀ i, free (t i) = true
  moves : ∀ i, dist (s i) (t i) ≤ 1
  vertex : ∀ i j, t i = t j → i = j
  noSwap : ∀ i j, i ≠ j → ¬ (t i = s j ∧ t j = s i)

/-- The program that checks one tick. -/
def checkStep {n : Nat} (free : Cell → Bool) (s t : State n) : Bool :=
  (List.finRange n).all fun i =>
    free (t i) && dist (s i) (t i) ≤ 1 &&
      (List.finRange n).all fun j =>
        i == j || (t i != t j && !(t i == s j && t j == s i))

/-- Soundness and completeness: the program accepts exactly the valid steps. -/
theorem checkStep_iff {n : Nat} (free : Cell → Bool) (s t : State n) :
    checkStep free s t = true ↔ ValidStep free s t := by
  simp only [checkStep, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne,
    Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  constructor
  · intro h
    refine ⟨fun i => (h i).1.1, fun i => (h i).1.2, ?_, ?_⟩
    · intro i j hij
      rcases (h i).2 j with he | hne
      · exact he
      · exact absurd hij hne.1
    · intro i j hij hswap
      rcases (h i).2 j with he | hne
      · exact hij he
      · rcases hne.2 with h' | h'
        · exact h' hswap.1
        · exact h' hswap.2
  · intro h i
    refine ⟨⟨h.onFloor i, h.moves i⟩, fun j => ?_⟩
    by_cases hij : i = j
    · exact Or.inl hij
    · refine Or.inr ⟨fun ht => hij (h.vertex i j ht), ?_⟩
      by_cases h' : t i = s j
      · exact Or.inr fun h'' => h.noSwap i j hij ⟨h', h''⟩
      · exact Or.inl h'

/-- Check every tick of a run that starts at `s`. -/
def checkRun {n : Nat} (free : Cell → Bool) (s : State n) : List (State n) → Bool
  | [] => true
  | t :: rest => checkStep free s t && checkRun free t rest

/-- Every state in an accepted run is safe, however long the run is. -/
theorem checkRun_safe {n : Nat} (free : Cell → Bool) (run : List (State n))
    (s : State n) (h₀ : Safe s) (h : checkRun free s run = true) :
    ∀ t ∈ s :: run, Safe t := by
  induction run generalizing s with
  | nil => simpa using h₀
  | cons t rest ih =>
    simp only [checkRun, Bool.and_eq_true] at h
    have ht : Safe t := ((checkStep_iff free s t).mp h.1).vertex
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact h₀
    · exact ih t ht h.2 u hu

/-- The specification is not vacuous: a safe fleet on free cells may wait. -/
theorem wait_valid {n : Nat} (free : Cell → Bool) (s : State n)
    (hs : Safe s) (hf : ∀ i, free (s i) = true) : ValidStep free s s where
  onFloor := hf
  moves i := by simp [dist]
  vertex := hs
  noSwap i j hij h := hij (hs i j h.1)

end Fleet
