import AlmostSpecG2.Junction
import AlmostSpecG2.UConditions

/-! # Maximal pairs for two-word gluing

The maximal-pair argument of Theorem U (Lemma S) uses almost specification only through two-word
gluing. This file redoes it from the junction property, in a relative form: pairs `(a, b)` with
`a ∈ L`, `b ∈ Y`, budgets `r` on the left word and `s` on the right word.

* `localiseR` (Lemma L / Lemma S(a)): for a pair attaining the GLOBAL maximum of the least total
  number of changes, extensions `w a`, `b z` (with `b z ∈ Y`) are glued without touching `w, z`.
* `markersJ` (Lemma S(b,c)): markers `U, V, U', V'` with `pU, Vq ∈ L ⟹ pU'V'q ∈ L`, from `J(M,M)`.
* `uniqueMME_J`: Theorem U's conclusion for an irreducible entropy-minimal language with `J(M,M)`.
-/

set_option linter.unusedSectionVars false

namespace AlmostSpecG2

open Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `(a, b)` needs at least `i` changes in total to be glued, with at most `r` changes in `a`
and at most `s` changes in `b`. -/
def NeedsR (L : Set (List α)) (r s : ℕ) (a b : List α) (i : ℕ) : Prop :=
  ∀ a' b' : List α, a'.length = a.length → b'.length = b.length → ham a a' ≤ r →
    ham b b' ≤ s → a' ++ b' ∈ L → i ≤ ham a a' + ham b b'

/-- The GLOBAL maximum, over `a ∈ L` and `b ∈ Y`, of the least total number of changes. -/
noncomputable def imaxR (L Y : Set (List α)) (r s : ℕ) : ℕ :=
  Nat.findGreatest (fun i => ∃ a ∈ L, ∃ b ∈ Y, NeedsR L r s a b i) (r + s)

lemma imaxR_spec {L Y : Set (List α)} {r s : ℕ} (h0L : [] ∈ L) (h0Y : [] ∈ Y) :
    ∃ a ∈ L, ∃ b ∈ Y, NeedsR L r s a b (imaxR L Y r s) := by
  unfold imaxR
  exact Nat.findGreatest_spec (P := fun i => ∃ a ∈ L, ∃ b ∈ Y, NeedsR L r s a b i) (m := 0)
    (Nat.zero_le _) ⟨[], h0L, [], h0Y, fun _ _ _ _ _ _ _ => Nat.zero_le _⟩

lemma repairR {L Y : Set (List α)} {r s : ℕ} (hJ : Junction r s L) (hYL : Y ⊆ L)
    {a b : List α} (ha : a ∈ L) (hb : b ∈ Y) :
    ∃ a' b' : List α, a'.length = a.length ∧ b'.length = b.length ∧ ham a a' ≤ r ∧
      ham b b' ≤ s ∧ a' ++ b' ∈ L ∧ ham a a' + ham b b' ≤ imaxR L Y r s := by
  by_contra hc
  have hN : NeedsR L r s a b (imaxR L Y r s + 1) := by
    intro a' b' h1 h2 h3 h4 h5
    by_contra h6
    exact hc ⟨a', b', h1, h2, h3, h4, h5, by omega⟩
  by_cases hle : imaxR L Y r s + 1 ≤ r + s
  · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle ⟨a, ha, b, hb, hN⟩
  · obtain ⟨a', b', h1, h2, h3, h4, h5⟩ := hJ a ha b (hYL hb)
    have := hN a' b' h1 h2 h3 h4 h5
    omega

/-- **Localisation (Lemma L; Lemma S(a) when `Y = L`).** If `(a, b)` attains the global maximum,
then for extensions `w a ∈ L` and `b z ∈ Y` there is a repair touching only `a` and `b`. -/
lemma localiseR {L Y : Set (List α)} {r s : ℕ} (hL : IsLang L) (hJ : Junction r s L)
    (hYL : Y ⊆ L) {a b : List α} (hN : NeedsR L r s a b (imaxR L Y r s)) {w z : List α}
    (hw : w ++ a ∈ L) (hz : b ++ z ∈ Y) :
    ∃ a' b' : List α, a'.length = a.length ∧ b'.length = b.length ∧ w ++ a' ++ b' ++ z ∈ L := by
  obtain ⟨A, B, hA, hB, hA2, hB2, hAB, htot⟩ := repairR hJ hYL hw hz
  obtain ⟨w', a', rfl, hw', ha'⟩ := exists_split_of_length (u₁ := w) (u₂ := a) (w := A)
    (by simpa using hA)
  obtain ⟨b', z', rfl, hb', hz'⟩ := exists_split_of_length (u₁ := b) (u₂ := z) (w := B)
    (by simpa using hB)
  rw [ham_append _ _ hw'.symm] at hA2 htot
  rw [ham_append _ _ hb'.symm] at hB2 htot
  have hmid : a' ++ b' ∈ L := hL.factorial.mid (u := w') (w := z')
    (by simpa [List.append_assoc] using hAB)
  have := hN a' b' ha' hb' (by omega) (by omega) hmid
  have hw0 : w' = w := (ham_eq_zero hw'.symm (by omega)).symm
  have hz0 : z' = z := (ham_eq_zero hz'.symm (by omega)).symm
  subst hw0 hz0
  exact ⟨a', b', ha', hb', by simpa [List.append_assoc] using hAB⟩

/-- Extending the right word of a pair keeps the lower bound on the number of changes. -/
lemma NeedsR.extend {L : Set (List α)} (hL : IsLang L) {r s : ℕ} {a b : List α} {i : ℕ}
    (h : NeedsR L r s a b i) (e : List α) : NeedsR L r s a (b ++ e) i := by
  intro a' B h1 h2 h3 h4 h5
  obtain ⟨b', e', rfl, hb', he'⟩ := exists_split_of_length (u₁ := b) (u₂ := e) (w := B)
    (by simpa using h2)
  rw [ham_append _ _ hb'.symm] at h4 ⊢
  have := h a' b' h1 hb' h3 (by omega)
    (hL.factorial.left (v := e') (by simpa [List.append_assoc] using h5))
  omega

/-- **Lemma S(b,c) from two-word gluing: markers.** There are `U, V, U', V'` with `VU ∈ L`,
`U, U'` nonempty and `pU ∈ L ∧ Vq ∈ L ⟹ pU'V'q ∈ L`. -/
theorem markersJ {L : Set (List α)} {M : ℕ} (hL : IsLang L) (h0 : [] ∈ L)
    (hirr : Irreducible L) (hJ : Junction M M L) :
    ∃ U V U' V' : List α, U ∈ L ∧ V ∈ L ∧ V ++ U ∈ L ∧ 1 ≤ U.length ∧ 1 ≤ U'.length ∧
      ∀ p q : List α, p ++ U ∈ L → V ++ q ∈ L → p ++ U' ++ V' ++ q ∈ L := by
  obtain ⟨a, ha, b, hb, hN⟩ := imaxR_spec (L := L) (Y := L) (r := M) (s := M) h0 h0
  have hex : ∃ k, ∃ w z : List α, (w ++ a ∈ L ∧ b ++ z ∈ L) ∧ (Dset L a b w z).card = k :=
    ⟨_, [], [], ⟨by simpa using ha, by simpa using hb⟩, rfl⟩
  obtain ⟨w0, z0, hv0, hk0⟩ := Nat.find_spec hex
  have stab : ∀ p q : List α, p ++ w0 ++ a ∈ L → b ++ (z0 ++ q) ∈ L →
      Dset L a b (p ++ w0) (z0 ++ q) = Dset L a b w0 z0 := by
    intro p q hp hq
    have hsub : Dset L a b (p ++ w0) (z0 ++ q) ⊆ Dset L a b w0 z0 := by
      intro x hx
      simp only [Dset, Finset.mem_filter] at hx ⊢
      refine ⟨hx.1, hL.factorial.mid (u := p) (w := q) ?_⟩
      simpa [List.append_assoc] using hx.2
    have hmin := Nat.find_min' hex ⟨p ++ w0, z0 ++ q, ⟨by simpa [List.append_assoc] using hp, hq⟩,
      rfl⟩
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  obtain ⟨α', β', hα', hβ', hmem⟩ := localiseR hL hJ (subset_refl L) hN hv0.1 hv0.2
  have hD : (α', β') ∈ Dset L a b w0 z0 := by
    simpa [Dset, hα', hβ', List.append_assoc] using hmem
  obtain ⟨x, hx⟩ := hL.2.1 _ hv0.1
  obtain ⟨t, ht⟩ := hirr _ hv0.2 _ hx
  refine ⟨x :: (w0 ++ a), b ++ z0 ++ t, x :: (w0 ++ α'), β' ++ z0 ++ t, hx,
    hL.factorial.left (v := x :: (w0 ++ a)) (by simpa using ht),
    by simpa using ht, by simp, by simp, ?_⟩
  intro p q hp hq
  have h1 : (p ++ [x]) ++ w0 ++ a ∈ L := by simpa [List.append_assoc] using hp
  have h2 : b ++ (z0 ++ (t ++ q)) ∈ L := by simpa [List.append_assoc] using hq
  have := stab (p ++ [x]) (t ++ q) h1 h2
  rw [← this] at hD
  simp only [Dset, Finset.mem_filter] at hD
  simpa [List.append_assoc] using hD.2

/-- **Theorem U, core, from two-word gluing.** An irreducible entropy-minimal language with
`J(M,M)` satisfies Climenhaga's conditions, so it has a unique MME. -/
theorem uniqueMME_J [MeasurableSpace α] [MeasurableSingletonClass α]
    (hcl : Climenhaga_general α) (heb : CP_entbigger α) {L : Set (List α)} (hL : IsLang L)
    (h0 : [] ∈ L) (hirr : Irreducible L) {M : ℕ} (hJ : Junction M M L)
    (hmin : EntropyMinimal L) : UniqueMME L := by
  obtain ⟨U, V, U', V', hU, hV, hVU, hU1, hU'1, hS⟩ := markersJ hL h0 hirr hJ
  have hcl' : ∀ s₁ s₂, s₁ ∈ Gset L U V → s₂ ∈ Gset L U V → s₁ ++ (U' ++ V') ++ s₂ ∈ Gset L U V :=
    fun _ _ h₁ h₂ => G_closure hL hS h₁ h₂
  have hτ : U' ++ V' ∈ L := by
    have := hS [] [] (by simpa using hU) (by simpa using hV); simpa using this
  have hτlen : 1 ≤ (U' ++ V').length := by simp; omega
  obtain ⟨Kp, εp, hεp, hFp⟩ := free_bound heb hL hmin hV
  obtain ⟨Ks, εs, hεs, hFs⟩ := free_bound heb hL hmin hU
  refine hcl L hL h0 (Cpset L V) (Gset L U V) (Csset L U) (fun w hw => hw.1) (fun w hw => hw.1)
    (fun w hw => hw.1) (fun w hw => decomp hL hVU hU1 hw)
    ⟨summable_of_succ_bound hεp (count_Cp_succ hL) hFp,
      summable_of_succ_bound hεs (count_Cs_succ hL) hFs⟩ ?_ ?_
  · refine ⟨(U' ++ V').length, hτlen, fun u hu v hv w hw x hx => ⟨_, _, _, hτ, hτ, hτ, rfl, rfl,
      rfl, ?_⟩⟩
    have := hcl' _ _ (hcl' _ _ (hcl' _ _ hu hv) hw) hx
    simpa [List.append_assoc] using this.1
  · refine ⟨(U' ++ V').length, hτlen, fun n ws hne hws => ⟨List.replicate (ws.length - 1)
      (U' ++ V'), ?_, ?_, ?_⟩⟩
    · have : ws.length ≠ 0 := by simpa using hne
      simp; omega
    · intro u hu
      rw [List.eq_of_mem_replicate hu]; exact ⟨hτ, rfl⟩
    · exact (interleave_mem hcl' ws hne (fun w hw => (hws w hw).1)).1

end AlmostSpecG2
