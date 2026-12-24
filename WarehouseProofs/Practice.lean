/-! Short examples to practise explaining aloud. -/

/-- Safe last element: the caller proves the list is nonempty. -/
def lastOf (l : List Nat) (h : l ≠ []) : Nat :=
  l[l.length - 1]'(by
    have := List.length_pos_iff.mpr h
    omega)

def sumOdd : Nat → Nat
  | 0 => 0
  | n + 1 => sumOdd n + (2 * n + 1)

/-- The sum of the first `n` odd numbers is `n * n`. -/
theorem sumOdd_eq (n : Nat) : sumOdd n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumOdd, ih, Nat.add_mul, Nat.mul_add]
    omega

/-- Vacuous: the hypotheses contradict each other, so anything follows. -/
theorem vacuous (n : Nat) (h₁ : n < 3) (h₂ : 5 < n) : n = 100 := by omega

/-- Natural-number division rounds down. -/
example : (1 : Nat) / 2 * 2 ≠ 1 := by decide
