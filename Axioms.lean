import AlmostSpecG2

open AlmostSpecG2

#print axioms theoremE_proof
#print axioms theoremE_fullSupport_proof
#print axioms theoremU_proof
#print axioms corollaryU2_proof
#print axioms AlmostSpecG2.Sanity.Lconst_not_AS
#print axioms AlmostSpecG2.Sanity.Lconst_not_entropyMinimal

/-! Additions for the `g ≤ 3` extension (`StatementG3.lean`, `MainG3.lean`). -/
#print axioms junctionLemma_proof
#print axioms junctionLemma3_proof
#print axioms theoremJ_proof
#print axioms theorem1_entMin_proof
#print axioms theorem1_proof
#print axioms theorem2_proof
#print axioms AlmostSpecG2.Sanity.Lconst_not_junction
#print axioms AlmostSpecG2.Sanity.Lconst_not_junction'

/-! The proved theorems have exactly the frozen statements. -/
section
variable (α : Type*) [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
example : TheoremE α := theoremE_proof α
example : TheoremE_fullSupport α := theoremE_fullSupport_proof α
example : TheoremU α := theoremU_proof α
example : CorollaryU2 α := corollaryU2_proof α
end

/-! The proved `g ≤ 3` theorems have exactly the frozen statements of `StatementG3.lean`. -/
section
example (α : Type*) [DecidableEq α] : JunctionLemma α := junctionLemma_proof α
example (α : Type*) [DecidableEq α] : JunctionLemma3 α := junctionLemma3_proof α
variable (α : Type*) [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
example : TheoremJ α := theoremJ_proof α
example : Theorem1_entMin α := theorem1_entMin_proof α
example : Theorem1 α := theorem1_proof α
example : Theorem2 α := theorem2_proof α
end
