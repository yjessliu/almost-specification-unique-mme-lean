import AlmostSpecG2.EntMinCore
import AlmostSpecG2.UConditions
import AlmostSpecG2.MeasureCentre

/-! # Proofs of the claims in `Statement.lean` -/

set_option linter.unusedSectionVars false

namespace AlmostSpecG2

open MeasureTheory

variable (α : Type*) [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

variable {α} in
lemma almostSpec_mono {L : Set (List α)} {g : ℕ → ℕ} {m : ℕ} (hAS : AlmostSpec g L)
    (hg : ∀ n, g n ≤ m) : AlmostSpec (fun _ => m) L := by
  intro ws hws
  obtain ⟨ws', hF, hf⟩ := hAS ws hws
  exact ⟨ws', hF.imp (fun {_ _} h => ⟨h.1, h.2.1, h.2.2.trans (hg _)⟩), hf⟩

variable {α} in
lemma nil_mem_of_almostSpec {L : Set (List α)} {g : ℕ → ℕ} (hAS : AlmostSpec g L) :
    ([] : List α) ∈ L := by
  obtain ⟨ws', hF, hf⟩ := hAS [] (by simp)
  rw [List.forall₂_nil_left_iff.mp hF] at hf
  simpa using hf

theorem theoremE_proof : TheoremE α := by
  intro hmc hlas hqt heb L hL g hg hAS
  have hASm := hmc L hL 2 (almostSpec_mono hAS hg)
  exact entMin_core hlas hqt heb (MC_isLang L) (MC_irreducible hASm) hASm

theorem theoremE_fullSupport_proof : TheoremE_fullSupport α := by
  intro hmc hlas hqt heb hvp L hL g hg hAS μ hμ w hw hzero
  have hE := theoremE_proof α hmc hlas hqt heb L hL g hg hAS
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

theorem theoremU_proof : TheoremU α := by
  intro hmc heb hvp hcl L hL g m hg hAS hmin
  have h0 := nil_mem_of_almostSpec hAS
  have hASm := hmc L hL m (almostSpec_mono hAS hg)
  obtain ⟨μ0, hμ0⟩ := (hvp L hL h0).2
  obtain ⟨μ, hμ, huniq⟩ := uniqueMME_core hcl heb (MC_isLang L) (nil_mem_MC hμ0.1)
    (MC_irreducible hASm) hASm hmin
  exact ⟨μ, (isMME_MC_iff hvp hL h0 μ).mp hμ,
    fun ν hν => huniq ν ((isMME_MC_iff hvp hL h0 ν).mpr hν)⟩

theorem corollaryU2_proof : CorollaryU2 α := by
  intro hmc hlas hqt heb hvp hcl L hL g hg hAS
  exact theoremU_proof α hmc heb hvp hcl L hL g 2 hg hAS
    (theoremE_proof α hmc hlas hqt heb L hL g hg hAS)

end AlmostSpecG2
