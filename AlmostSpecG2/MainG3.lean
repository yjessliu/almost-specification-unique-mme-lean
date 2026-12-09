import AlmostSpecG2.Reverse
import AlmostSpecG2.Main

/-! # Proofs of the claims in `StatementG3.lean` -/

set_option linter.unusedSectionVars false

namespace AlmostSpecG2

open MeasureTheory

theorem junctionLemma_proof (α : Type*) [DecidableEq α] : JunctionLemma α :=
  fun _ hL hirr _ _ _ _ hg hAS hm => junction_lemma hL hirr hg hAS hm

theorem junctionLemma3_proof (α : Type*) [DecidableEq α] : JunctionLemma3 α :=
  fun _ hL hirr _ hg hAS => junction_lemma3 hL hirr hg hAS

variable (α : Type*) [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

theorem theoremJ_proof : TheoremJ α :=
  fun hqt heb _ hL hirr _ hJ => entMin_J hqt heb hL hirr hJ

theorem theorem1_entMin_proof : Theorem1_entMin α := by
  intro hmc hqt heb L hL g hg hAS
  have hASm := hmc L hL 3 (almostSpec_mono hAS hg)
  have hirrM := MC_irreducible hASm
  have hJ := junction_lemma3 (MC_isLang L) hirrM (g := fun _ => 3) (fun _ => le_refl _) hASm
  exact entMin_J hqt heb (MC_isLang L) hirrM (m := 3) hJ.symm

theorem theorem1_proof : Theorem1 α := by
  intro hmc hqt heb hvp hcl L hL g hg hAS
  have hE : EntropyMinimal (MC L) := theorem1_entMin_proof α hmc hqt heb L hL g hg hAS
  refine ⟨hE, theoremU_proof α hmc heb hvp hcl L hL g 3 hg hAS hE, ?_⟩
  intro μ hμ w hw hzero
  have := hμ.1.1
  have hP := posLang_isLang hμ.1.2.1
  have hP0 : ([] : List α) ∈ PosLang μ := by
    show μ (cyl []) ≠ 0
    rw [measure_cyl_univ, measure_univ]; exact one_ne_zero
  have hlt := hE (PosLang μ) hP hP0 (posLang_sub_MC hμ.1) (fun h => (h ▸ hw : w ∈ PosLang μ) hzero)
  have hle := (hvp (PosLang μ) hP hP0).1 μ ⟨hμ.1.1, hμ.1.2.1, posLang_full hμ.1.2.1⟩
  have hMC := htop_mono (MC_sub L)
  have := hμ.2
  linarith

theorem theorem2_proof : Theorem2 α := by
  intro hqt heb hvp hcl L hL h0 hirr m hJ
  have hE := entMin_J hqt heb hL hirr hJ
  have hJM : Junction (m + 1) (m + 1) L :=
    hJ.elim (fun h => h.mono (by omega) (by omega)) (fun h => h.mono (by omega) (by omega))
  refine ⟨hE, uniqueMME_J hcl heb hL h0 hirr hJM hE, ?_⟩
  intro μ hμ w hw hzero
  have := hμ.1.1
  have hP := posLang_isLang hμ.1.2.1
  have hP0 : ([] : List α) ∈ PosLang μ := by
    show μ (cyl []) ≠ 0
    rw [measure_cyl_univ, measure_univ]; exact one_ne_zero
  have hlt := hE (PosLang μ) hP hP0 (posLang_sub hμ.1) (fun h => (h ▸ hw : w ∈ PosLang μ) hzero)
  have hle := (hvp (PosLang μ) hP hP0).1 μ ⟨hμ.1.1, hμ.1.2.1, posLang_full hμ.1.2.1⟩
  have := hμ.2
  linarith

end AlmostSpecG2
