import WarehouseProofs
/-! This file fails to compile if a main theorem gains an axiom or a `sorry`. -/

/-- info: 'Resolver.original_order_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Resolver.original_order_independent

/-- info: 'Resolver.repaired_order_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Resolver.repaired_order_independent

/-- info: 'Resolver.repair_conservative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Resolver.repair_conservative

/-- info: 'Fleet.checkStep_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Fleet.checkStep_iff

/-- info: 'Fleet.checkRun_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Fleet.checkRun_safe
