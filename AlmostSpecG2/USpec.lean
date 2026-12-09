import AlmostSpecG2.Entropy

/-! # Theorem U, combinatorial part: the maximal-total-changes pair (Lemma S), the markers
`U, V, U', V'`, and Climenhaga's conditions (I), (II'), (III), (IV'). -/

set_option linter.unusedSectionVars false

namespace AlmostSpecG2

open Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Two-word almost specification. -/
lemma as_two {L : Set (List α)} {m : ℕ} (hAS : AlmostSpec (fun _ => m) L) {a b : List α}
    (ha : a ∈ L) (hb : b ∈ L) :
    ∃ a' b' : List α, a'.length = a.length ∧ b'.length = b.length ∧ ham a a' ≤ m ∧
      ham b b' ≤ m ∧ a' ++ b' ∈ L := by
  obtain ⟨ws', h2, hfl⟩ := hAS [a, b] (by simp [ha, hb])
  rcases h2 with _ | ⟨⟨-, ha2, ha3⟩, h2⟩
  rcases h2 with _ | ⟨⟨-, hb2, hb3⟩, h3⟩
  rcases h3 with _ | _
  exact ⟨_, _, ha2, hb2, ha3, hb3, by simpa using hfl⟩

/-- `(a, b)` needs at least `i` changes in total to be glued (each word changed in at most
`m` places). -/
def NeedsU (L : Set (List α)) (m : ℕ) (a b : List α) (i : ℕ) : Prop :=
  ∀ a' b' : List α, a'.length = a.length → b'.length = b.length → ham a a' ≤ m →
    ham b b' ≤ m → a' ++ b' ∈ L → i ≤ ham a a' + ham b b'

/-- The GLOBAL maximum over pairs of the least total number of changes. -/
noncomputable def imax (L : Set (List α)) (m : ℕ) : ℕ :=
  Nat.findGreatest (fun i => ∃ a ∈ L, ∃ b ∈ L, NeedsU L m a b i) (2 * m)

lemma imax_spec {L : Set (List α)} {m : ℕ} (h0 : [] ∈ L) :
    ∃ a ∈ L, ∃ b ∈ L, NeedsU L m a b (imax L m) := by
  unfold imax
  exact Nat.findGreatest_spec (P := fun i => ∃ a ∈ L, ∃ b ∈ L, NeedsU L m a b i) (m := 0)
    (Nat.zero_le _) ⟨[], h0, [], h0, fun _ _ _ _ _ _ _ => Nat.zero_le _⟩

lemma repair_le_imax {L : Set (List α)} {m : ℕ} (hAS : AlmostSpec (fun _ => m) L)
    {a b : List α} (ha : a ∈ L) (hb : b ∈ L) :
    ∃ a' b' : List α, a'.length = a.length ∧ b'.length = b.length ∧ ham a a' ≤ m ∧
      ham b b' ≤ m ∧ a' ++ b' ∈ L ∧ ham a a' + ham b b' ≤ imax L m := by
  by_contra hc
  have hN : NeedsU L m a b (imax L m + 1) := by
    intro a' b' h1 h2 h3 h4 h5
    by_contra h6
    exact hc ⟨a', b', h1, h2, h3, h4, h5, by omega⟩
  by_cases hle : imax L m + 1 ≤ 2 * m
  · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle ⟨a, ha, b, hb, hN⟩
  · obtain ⟨a', b', h1, h2, h3, h4, h5⟩ := as_two hAS ha hb
    have := hN a' b' h1 h2 h3 h4 h5
    omega

/-- **Lemma S(a) (localisation).** If `(a, b)` attains the global maximum, then for any
extensions `w a ∈ L`, `b z ∈ L` there is a repair touching only `a` and `b`. -/
lemma localise {L : Set (List α)} {m : ℕ} (hL : IsLang L) (hAS : AlmostSpec (fun _ => m) L)
    {a b : List α} (hN : NeedsU L m a b (imax L m)) {w z : List α}
    (hw : w ++ a ∈ L) (hz : b ++ z ∈ L) :
    ∃ a' b' : List α, a'.length = a.length ∧ b'.length = b.length ∧ w ++ a' ++ b' ++ z ∈ L := by
  obtain ⟨A, B, hA, hB, hA2, hB2, hAB, htot⟩ := repair_le_imax hAS hw hz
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

/-- The set `D(w, z)` of middle words making `w · · z` legal. -/
noncomputable def Dset (L : Set (List α)) (a b w z : List α) : Finset (List α × List α) :=
  (wordsOfLen a.length ×ˢ wordsOfLen b.length).filter (fun p => w ++ p.1 ++ p.2 ++ z ∈ L)

/-- **Lemma S(b,c): markers.** There are `U, V, U', V'` with `VU ∈ L` and
`pU ∈ L ∧ Vq ∈ L ⟹ pU'V'q ∈ L`. -/
theorem markers {L : Set (List α)} {m : ℕ} (hL : IsLang L) (h0 : [] ∈ L)
    (hirr : Irreducible L) (hAS : AlmostSpec (fun _ => m) L) :
    ∃ U V U' V' : List α, U ∈ L ∧ V ∈ L ∧ V ++ U ∈ L ∧ 1 ≤ U.length ∧ 1 ≤ U'.length ∧
      ∀ p q : List α, p ++ U ∈ L → V ++ q ∈ L → p ++ U' ++ V' ++ q ∈ L := by
  obtain ⟨a, ha, b, hb, hN⟩ := imax_spec (m := m) h0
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
  obtain ⟨α', β', hα', hβ', hmem⟩ := localise hL hAS hN hv0.1 hv0.2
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

end AlmostSpecG2
