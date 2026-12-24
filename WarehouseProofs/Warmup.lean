/-! Warm-up: generalising an accumulator, and list-index edge cases. -/

def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n

theorem two_mul_sumTo (n : Nat) : 2 * sumTo n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo, Nat.mul_add, ih]
    simp only [Nat.add_mul]
    omega

def sumAcc : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => sumAcc xs (acc + x)

/-- The accumulator must be general, or the induction hypothesis is too weak. -/
theorem sumAcc_eq (xs : List Nat) (acc : Nat) : sumAcc xs acc = acc + xs.sum := by
  induction xs generalizing acc with
  | nil => simp [sumAcc]
  | cons x xs ih => simp [sumAcc, ih, Nat.add_assoc]

/-- Natural subtraction truncates, so the hypothesis is needed. -/
theorem sub_add_back (a b : Nat) (h : b ≤ a) : a - b + b = a := by omega

example : ¬ ∀ a b : Nat, a - b + b = a := by
  intro h
  have := h 0 1
  omega
