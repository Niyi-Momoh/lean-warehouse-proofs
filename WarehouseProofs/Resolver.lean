/-!
# Order-independent conflict resolution

Models the resolver in the Python LEC asset agent. Updates are compared by event time,
then source reliability, then sequence number, then source. The current update is kept
unless the incoming one is strictly greater.
-/

namespace Resolver

structure Update where
  time : Nat
  reliability : Nat
  seq : Nat
  source : Nat
  value : Nat
deriving DecidableEq, Repr

/-- The four-part key used by the Python code, compared left to right. -/
def KeyLt (a b : Update) : Prop :=
  a.time < b.time ∨ a.time = b.time ∧
    (a.reliability < b.reliability ∨ a.reliability = b.reliability ∧
      (a.seq < b.seq ∨ a.seq = b.seq ∧ a.source < b.source))

/-- The repaired order: the value is a final tie-break. -/
def FullLt (a b : Update) : Prop :=
  KeyLt a b ∨ ¬ KeyLt b a ∧ a.value < b.value

instance (a b : Update) : Decidable (KeyLt a b) := by unfold KeyLt; infer_instance
instance (a b : Update) : Decidable (FullLt a b) := by unfold FullLt; infer_instance

/-- Keep the current update unless the incoming one is strictly greater. -/
def pick (lt : Update → Update → Prop) [DecidableRel lt] (cur inc : Update) : Update :=
  if lt cur inc then inc else cur

section General

variable {lt : Update → Update → Prop} [DecidableRel lt]

/-- The result is always one of the inputs. -/
theorem fold_mem (l : List Update) (s : Update) : l.foldl (pick lt) s ∈ s :: l := by
  induction l generalizing s with
  | nil => simp
  | cons x xs ih =>
    have h := ih (pick lt s x)
    simp only [List.foldl_cons, List.mem_cons] at h ⊢
    rcases h with h | h
    · rw [h]
      unfold pick
      split <;> simp
    · exact Or.inr (Or.inr h)

/-- No input is strictly greater than the result. -/
theorem fold_max (irrefl : ∀ a, ¬ lt a a)
    (cotrans : ∀ a b c, ¬ lt a b → ¬ lt b c → ¬ lt a c)
    (asymm : ∀ a b, lt a b → ¬ lt b a)
    (l : List Update) (s : Update) :
    ∀ u ∈ s :: l, ¬ lt (l.foldl (pick lt) s) u := by
  induction l generalizing s with
  | nil => simpa using irrefl s
  | cons x xs ih =>
    intro u hu
    have h := ih (pick lt s x)
    have hr := h (pick lt s x) (by simp)
    have hs : ¬ lt (pick lt s x) s := by
      unfold pick
      split
      · next hlt => exact asymm _ _ hlt
      · exact irrefl s
    have hx : ¬ lt (pick lt s x) x := by
      unfold pick
      split
      · exact irrefl x
      · assumption
    simp only [List.foldl_cons]
    simp only [List.mem_cons] at hu
    rcases hu with rfl | rfl | hu
    · exact cotrans _ _ _ hr hs
    · exact cotrans _ _ _ hr hx
    · exact h u (by simp [hu])

/-- Two orderings of the same updates agree, if incomparable updates are equal. -/
theorem fold_perm (irrefl : ∀ a, ¬ lt a a)
    (cotrans : ∀ a b c, ¬ lt a b → ¬ lt b c → ¬ lt a c)
    (asymm : ∀ a b, lt a b → ¬ lt b a)
    {s t : Update} {l m : List Update} (hp : (s :: l).Perm (t :: m))
    (ties : ∀ a ∈ s :: l, ∀ b ∈ s :: l, ¬ lt a b → ¬ lt b a → a = b) :
    l.foldl (pick lt) s = m.foldl (pick lt) t := by
  have h₁ := fold_mem (lt := lt) l s
  have h₂ := hp.mem_iff.mpr (fold_mem (lt := lt) m t)
  exact ties _ h₁ _ h₂
    (fold_max irrefl cotrans asymm l s _ h₂)
    (fold_max irrefl cotrans asymm m t _ (hp.mem_iff.mp h₁))

end General

/-- The original resolver is order-independent only if equal keys mean equal updates. -/
theorem original_order_independent {s t : Update} {l m : List Update}
    (hp : (s :: l).Perm (t :: m))
    (ties : ∀ a ∈ s :: l, ∀ b ∈ s :: l, ¬ KeyLt a b → ¬ KeyLt b a → a = b) :
    l.foldl (pick KeyLt) s = m.foldl (pick KeyLt) t :=
  fold_perm (by intro a; unfold KeyLt; omega)
    (by intro a b c; unfold KeyLt; omega)
    (by intro a b; unfold KeyLt; omega) hp ties

theorem full_total (a b : Update) (h₁ : ¬ FullLt a b) (h₂ : ¬ FullLt b a) : a = b := by
  cases a; cases b
  simp only [FullLt, KeyLt, Update.mk.injEq] at *
  omega

/-- The repaired resolver is order-independent with no extra assumption. -/
theorem repaired_order_independent {s t : Update} {l m : List Update}
    (hp : (s :: l).Perm (t :: m)) :
    l.foldl (pick FullLt) s = m.foldl (pick FullLt) t :=
  fold_perm (by intro a; unfold FullLt KeyLt; omega)
    (by intro a b c; unfold FullLt KeyLt; omega)
    (by intro a b; unfold FullLt KeyLt; omega) hp
    (fun a _ b _ => full_total a b)

/-- The repair never changes a result that the original key already decided. -/
theorem repair_conservative (a b : Update) (h : KeyLt a b ∨ KeyLt b a) :
    pick FullLt a b = pick KeyLt a b := by
  have : FullLt a b ↔ KeyLt a b := by
    unfold FullLt KeyLt at *
    omega
  simp [pick, this]

end Resolver
