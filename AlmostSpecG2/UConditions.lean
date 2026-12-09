import AlmostSpecG2.USpec

/-! # Theorem U, combinatorial part: the collections `C^p, G, C^s` and Climenhaga's conditions -/

set_option linter.unusedSectionVars false

namespace AlmostSpecG2

open Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The cores `G = {s ∈ L : V s U ∈ L}`. -/
def Gset (L : Set (List α)) (U V : List α) : Set (List α) := {s | s ∈ L ∧ V ++ s ++ U ∈ L}

/-- Words in which `V` occurs at most as a suffix. -/
def Cpset (L : Set (List α)) (V : List α) : Set (List α) :=
  {w | w ∈ L ∧ ∀ a b, w = a ++ V ++ b → b = []}

/-- Words in which `U` occurs at most as a prefix. -/
def Csset (L : Set (List α)) (U : List α) : Set (List α) :=
  {w | w ∈ L ∧ ∀ a b, w = a ++ U ++ b → a = []}

section
variable {L : Set (List α)} {U V U' V' : List α}

lemma G_closure (hL : IsLang L)
    (hS : ∀ p q : List α, p ++ U ∈ L → V ++ q ∈ L → p ++ U' ++ V' ++ q ∈ L)
    {s₁ s₂ : List α} (h₁ : s₁ ∈ Gset L U V) (h₂ : s₂ ∈ Gset L U V) :
    s₁ ++ (U' ++ V') ++ s₂ ∈ Gset L U V := by
  have := hS (V ++ s₁) (s₂ ++ U) (by simpa [List.append_assoc] using h₁.2)
    (by simpa [List.append_assoc] using h₂.2)
  exact ⟨hL.factorial.mid (u := V) (w := U) (by simpa [List.append_assoc] using this),
    by simpa [List.append_assoc] using this⟩

lemma interleave_mem {G : Set (List α)} {τ : List α}
    (hcl : ∀ s₁ s₂, s₁ ∈ G → s₂ ∈ G → s₁ ++ τ ++ s₂ ∈ G) :
    ∀ ws : List (List α), ws ≠ [] → (∀ w ∈ ws, w ∈ G) →
      interleave ws (List.replicate (ws.length - 1) τ) ∈ G
  | [], h, _ => absurd rfl h
  | [w], _, hw => by simpa [interleave] using hw w (by simp)
  | w :: w₂ :: rest, _, hw => by
    have ih := interleave_mem hcl (w₂ :: rest) (by simp)
      (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    have hlen : (w :: w₂ :: rest).length - 1 = (w₂ :: rest).length - 1 + 1 := by simp
    rw [hlen, List.replicate_succ]
    simp only [interleave]
    exact hcl _ _ (hw w (by simp)) (by simpa using ih)

lemma nil_mem_Cp (h0 : [] ∈ L) : [] ∈ Cpset L V := by
  refine ⟨h0, fun a b h => ?_⟩
  have := congrArg List.length h
  simp at this
  exact List.length_eq_zero_iff.mp (by omega)

lemma nil_mem_Cs (h0 : [] ∈ L) (hU : 1 ≤ U.length) : [] ∈ Csset L U := by
  refine ⟨h0, fun a b h => ?_⟩
  have := congrArg List.length h
  simp at this
  omega

/-- Climenhaga's condition (I): every word decomposes as `u^p v u^s`. -/
lemma decomp (hL : IsLang L) (hVU : V ++ U ∈ L) (hU : 1 ≤ U.length) {w : List α}
    (hw : w ∈ L) : ∃ up ∈ Cpset L V, ∃ v ∈ Gset L U V, ∃ us ∈ Csset L U, w = up ++ v ++ us := by
  have h0 : [] ∈ L := hL.factorial.nil_mem hw
  have hGnil : [] ∈ Gset L U V := ⟨h0, by simpa using hVU⟩
  by_cases hV : ∃ a b, w = a ++ V ++ b
  · -- the first occurrence of `V`
    have hex : ∃ n, ∃ a b, w = a ++ V ++ b ∧ (a ++ V).length = n := by
      obtain ⟨a, b, h⟩ := hV; exact ⟨_, a, b, h, rfl⟩
    obtain ⟨a, R, hwR, hn⟩ := Nat.find_spec hex
    have hP : a ++ V ∈ Cpset L V := by
      refine ⟨hL.factorial.left (v := R) (by rw [← hwR]; exact hw), fun a' b' h => ?_⟩
      by_contra hb
      have hlt : (a' ++ V).length < (a ++ V).length := by
        have := congrArg List.length h
        have : 1 ≤ b'.length := List.length_pos_iff.mpr hb
        simp at *; omega
      have := Nat.find_min' hex ⟨a', b' ++ R, by rw [hwR, h]; simp [List.append_assoc], rfl⟩
      omega
    by_cases hUR : ∃ s b, R = s ++ U ++ b
    · -- the last occurrence of `U` in `R`
      have hex2 : ∃ n, ∃ s b, R = s ++ U ++ b ∧ (U ++ b).length = n := by
        obtain ⟨s, b, h⟩ := hUR; exact ⟨_, s, b, h, rfl⟩
      obtain ⟨s, b, hRs, hn2⟩ := Nat.find_spec hex2
      have hS : U ++ b ∈ Csset L U := by
        refine ⟨hL.factorial.right (u := a ++ V ++ s) ?_, fun a' b' h => ?_⟩
        · rw [hwR, hRs] at hw; simpa [List.append_assoc] using hw
        · by_contra ha
          have hlt : (U ++ b').length < (U ++ b).length := by
            have := congrArg List.length h
            have : 1 ≤ a'.length := List.length_pos_iff.mpr ha
            simp at *; omega
          have := Nat.find_min' hex2 ⟨s ++ a', b', by rw [hRs, List.append_assoc s U b, h]; simp [List.append_assoc], rfl⟩
          omega
      have hw' : w = a ++ V ++ s ++ U ++ b := by rw [hwR, hRs]; simp [List.append_assoc]
      have hs : s ∈ Gset L U V := by
        rw [hw'] at hw
        exact ⟨hL.factorial.mid (u := a ++ V) (w := U ++ b) (by simpa [List.append_assoc] using hw),
          hL.factorial.mid (u := a) (w := b) (by simpa [List.append_assoc] using hw)⟩
      exact ⟨a ++ V, hP, s, hs, U ++ b, hS, by rw [hw']; simp [List.append_assoc]⟩
    · refine ⟨a ++ V, hP, [], hGnil, R, ⟨hL.factorial.right (u := a ++ V) (by rw [← hwR]; exact hw),
        fun a' b' h => (hUR ⟨a', b', h⟩).elim⟩, by simp [hwR]⟩
  · exact ⟨w, ⟨hw, fun a b h => (hV ⟨a, b, h⟩).elim⟩, [], hGnil, [], nil_mem_Cs h0 hU, by simp⟩

lemma count_Cp_succ (hL : IsLang L) (i : ℕ) :
    count (Cpset L V) (i + 1) ≤ count (freeOf L V) i * Fintype.card α := by
  unfold count
  have hsub : level (Cpset L V) (i + 1) ⊆
      (fun p : List α × α => p.1 ++ [p.2]) '' (level (freeOf L V) i ×ˢ Set.univ) := by
    intro w hw
    rcases List.eq_nil_or_concat w with h | ⟨w0, x, rfl⟩
    · subst h; simp [level] at hw
    · refine ⟨(w0, x), ⟨⟨⟨hL.factorial.left (by simpa using hw.1.1), fun hin => ?_⟩, ?_⟩, trivial⟩,
        by simp⟩
      · obtain ⟨a, b, h⟩ := hin
        simp only at h
        have := hw.1.2 a (b ++ [x]) (by rw [← h]; simp)
        simp at this
      · have := hw.2; simp at this; exact this
  calc (level (Cpset L V) (i + 1)).ncard
      ≤ ((fun p : List α × α => p.1 ++ [p.2]) '' (level (freeOf L V) i ×ˢ Set.univ)).ncard :=
        Set.ncard_le_ncard hsub (((level_finite _ _).prod Set.finite_univ).image _)
    _ ≤ (level (freeOf L V) i ×ˢ (Set.univ : Set α)).ncard :=
        Set.ncard_image_le ((level_finite _ _).prod Set.finite_univ)
    _ = (level (freeOf L V) i).ncard * Fintype.card α := by
        rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card]

lemma count_Cs_succ (hL : IsLang L) (i : ℕ) :
    count (Csset L U) (i + 1) ≤ count (freeOf L U) i * Fintype.card α := by
  unfold count
  have hsub : level (Csset L U) (i + 1) ⊆
      (fun p : List α × α => p.2 :: p.1) '' (level (freeOf L U) i ×ˢ Set.univ) := by
    intro w hw
    rcases w with _ | ⟨x, w0⟩
    · simp [level] at hw
    · refine ⟨(w0, x), ⟨⟨⟨hL.factorial.right (u := [x]) hw.1.1, fun hin => ?_⟩, ?_⟩,
        trivial⟩, rfl⟩
      · obtain ⟨a, b, h⟩ := hin
        simp only at h
        have := hw.1.2 (x :: a) b (by rw [← h]; simp)
        simp at this
      · have := hw.2; simp at this; exact this
  calc (level (Csset L U) (i + 1)).ncard
      ≤ ((fun p : List α × α => p.2 :: p.1) '' (level (freeOf L U) i ×ˢ Set.univ)).ncard :=
        Set.ncard_le_ncard hsub (((level_finite _ _).prod Set.finite_univ).image _)
    _ ≤ (level (freeOf L U) i ×ˢ (Set.univ : Set α)).ncard :=
        Set.ncard_image_le ((level_finite _ _).prod Set.finite_univ)
    _ = (level (freeOf L U) i).ncard * Fintype.card α := by
        rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card]

/-- Summability from a bound on the successor terms. -/
lemma summable_of_succ_bound {C : Set (List α)} {F : Set (List α)} {h K ε : ℝ} (hε : 0 < ε)
    (hC : ∀ i, count C (i + 1) ≤ count F i * Fintype.card α)
    (hF : ∀ n : ℕ, (count F n : ℝ) ≤ K * Real.exp (n * (h - ε))) :
    Summable (fun i : ℕ => (count C i : ℝ) * Real.exp (-(i * h))) := by
  rw [← summable_nat_add_iff 1]
  have hg : Summable (fun i : ℕ => (Fintype.card α * K * Real.exp (-h)) * Real.exp (-ε) ^ i) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) hg
  have h1 : (count C (i + 1) : ℝ) ≤ (K * Real.exp (i * (h - ε))) * Fintype.card α := by
    calc (count C (i + 1) : ℝ) ≤ (count F i : ℝ) * Fintype.card α := by exact_mod_cast hC i
      _ ≤ _ := mul_le_mul_of_nonneg_right (hF i) (by positivity)
  have h2 : Real.exp (i * (h - ε)) * Real.exp (-(((i + 1 : ℕ) : ℝ) * h)) =
      Real.exp (-h) * Real.exp (-ε) ^ i := by
    rw [← Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_add]; push_cast; ring_nf
  calc (count C (i + 1) : ℝ) * Real.exp (-(((i + 1 : ℕ) : ℝ) * h))
      ≤ ((K * Real.exp (i * (h - ε))) * Fintype.card α) * Real.exp (-(((i + 1 : ℕ) : ℝ) * h)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (Fintype.card α * K) * (Real.exp (i * (h - ε)) * Real.exp (-(((i + 1 : ℕ) : ℝ) * h))) := by
        ring
    _ = (Fintype.card α * K * Real.exp (-h)) * Real.exp (-ε) ^ i := by
        rw [h2]; ring

end

/-- **Theorem U, core.** For an irreducible entropy-minimal subshift with almost specification
for a constant mistake function, Climenhaga's conditions hold, so it has a unique MME. -/
theorem uniqueMME_core [MeasurableSpace α] [MeasurableSingletonClass α]
    (hcl : Climenhaga_general α) (heb : CP_entbigger α) {L : Set (List α)} (hL : IsLang L)
    (h0 : [] ∈ L) (hirr : Irreducible L) {m : ℕ} (hAS : AlmostSpec (fun _ => m) L)
    (hmin : EntropyMinimal L) : UniqueMME L := by
  obtain ⟨U, V, U', V', hU, hV, hVU, hU1, hU'1, hS⟩ := markers hL h0 hirr hAS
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
