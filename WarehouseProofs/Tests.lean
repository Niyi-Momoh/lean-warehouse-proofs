import WarehouseProofs.Resolver
import WarehouseProofs.Fleet
/-! Concrete examples. The build fails if any of these is wrong. -/

open Resolver Fleet

/-! ## Resolver -/

def a : Update := ⟨1, 1, 1, 1, 10⟩
def b : Update := ⟨1, 1, 1, 1, 20⟩   -- same key as `a`, different value
def late : Update := ⟨2, 1, 1, 1, 5⟩

-- The original resolver depends on arrival order when keys tie.
example : pick KeyLt a b ≠ pick KeyLt b a := by decide
-- The repaired resolver does not.
example : pick FullLt a b = pick FullLt b a := by decide
-- A later event wins in both arrival orders.
example : pick KeyLt a late = late ∧ pick KeyLt late a = late := by decide

/-! ## Fleet: a 3 by 3 floor with a wall at (1, 1) -/

def floor (c : Cell) : Bool := c.1 < 3 && c.2 < 3 && c != (1, 1)
def pair (x y : Cell) : State 2 := fun i => if i = 0 then x else y

#guard checkStep floor (pair (0, 0) (2, 2)) (pair (0, 1) (2, 2))    -- one robot moves
#guard checkStep floor (pair (0, 0) (0, 1)) (pair (1, 0) (0, 0))    -- following is allowed
#guard !checkStep floor (pair (0, 0) (0, 1)) (pair (0, 1) (0, 0))   -- swap
#guard !checkStep floor (pair (0, 0) (0, 2)) (pair (0, 1) (0, 1))   -- shared cell
#guard !checkStep floor (pair (0, 0) (2, 2)) (pair (0, 2) (2, 2))   -- jump
#guard !checkStep floor (pair (0, 1) (2, 2)) (pair (1, 1) (2, 2))   -- wall
#guard checkRun floor (pair (0, 0) (2, 2))
  [pair (0, 1) (2, 1), pair (0, 2) (2, 0), pair (1, 2) (1, 0)]
