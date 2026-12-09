import AlmostSpecG2

open AlmostSpecG2

#print axioms theoremE_proof
#print axioms theoremE_fullSupport_proof
#print axioms theoremU_proof
#print axioms corollaryU2_proof
#print axioms AlmostSpecG2.Sanity.Lconst_not_AS
#print axioms AlmostSpecG2.Sanity.Lconst_not_entropyMinimal

/-! The proved theorems have exactly the frozen statements. -/
section
variable (α : Type*) [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
example : TheoremE α := theoremE_proof α
example : TheoremE_fullSupport α := theoremE_fullSupport_proof α
example : TheoremU α := theoremU_proof α
example : CorollaryU2 α := corollaryU2_proof α
end
