import AlmostSpecG2.EntMinJ

/-! # The mirror case: reversing a language

The reversed language (all words read backwards; the subshift with all points read backwards)
is a language with the same word counts and entropy; it is irreducible iff the original is, its
sub-languages are the reversals of the original's, and `J(a,b)` becomes `J(b,a)`. So Theorem J
for `J(m,1)` follows from the case `J(1,m)`. -/

set_option linter.unusedSectionVars false

namespace AlmostSpecG2

open Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The reversed language. -/
def revL (L : Set (List α)) : Set (List α) := {w | w.reverse ∈ L}

@[simp] lemma mem_revL {L : Set (List α)} {w : List α} : w ∈ revL L ↔ w.reverse ∈ L := Iff.rfl

@[simp] lemma revL_revL (L : Set (List α)) : revL (revL L) = L := by
  ext w; simp

lemma ham_reverse : ∀ {u v : List α}, u.length = v.length → ham u.reverse v.reverse = ham u v
  | [], v, h => by
    have : v = [] := List.length_eq_zero_iff.mp (by simpa using h.symm)
    subst this; simp
  | a :: u, [], h => by simp at h
  | a :: u, b :: v, h => by
    have h' : u.length = v.length := by simpa using h
    rw [List.reverse_cons, List.reverse_cons, ham_append _ _ (by simpa using h'),
      ham_reverse h', ham_cons, ham_cons]
    simp only [ham_nil_left]
    omega

lemma revL_isLang {L : Set (List α)} (hL : IsLang L) : IsLang (revL L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u w hw huw
    exact hL.factorial _ _ hw (List.reverse_infix.mpr huw)
  · intro w hw
    obtain ⟨a, ha⟩ := hL.2.2 _ hw
    exact ⟨a, by simpa using ha⟩
  · intro w hw
    obtain ⟨a, ha⟩ := hL.2.1 _ hw
    exact ⟨a, by simpa using ha⟩

lemma revL_irreducible {L : Set (List α)} (hirr : Irreducible L) : Irreducible (revL L) := by
  intro u hu v hv
  obtain ⟨t, ht⟩ := hirr _ hv _ hu
  exact ⟨t.reverse, by simpa [List.append_assoc] using ht⟩

lemma revL_junction {L : Set (List α)} {a b : ℕ} (hJ : Junction a b L) :
    Junction b a (revL L) := by
  intro c hc x hx
  obtain ⟨x', c', hx'l, hc'l, hx'h, hc'h, hmem⟩ := hJ _ hx _ hc
  refine ⟨c'.reverse, x'.reverse, by simpa using hc'l, by simpa using hx'l, ?_, ?_,
    by simpa using hmem⟩
  · rw [← ham_reverse (by simpa using hc'l.symm)]; simpa using hc'h
  · rw [← ham_reverse (by simpa using hx'l.symm)]; simpa using hx'h

lemma count_revL (L : Set (List α)) (n : ℕ) : count (revL L) n = count L n := by
  unfold count
  have : level (revL L) n = List.reverse '' level L n := by
    ext w
    simp only [level, Set.mem_ofPred_eq, mem_revL, Set.mem_image]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨w.reverse, ⟨h1, by simpa using h2⟩, by simp⟩
    · rintro ⟨v, ⟨h1, h2⟩, rfl⟩; exact ⟨by simpa using h1, by simpa using h2⟩
  rw [this, Set.ncard_image_of_injective _ List.reverse_injective]

lemma htop_revL (L : Set (List α)) : htop (revL L) = htop L := by
  unfold htop; simp only [count_revL]

lemma entropyMinimal_revL {K : Set (List α)} (hK : EntropyMinimal K) :
    EntropyMinimal (revL K) := by
  intro L' hL' h0' hsub hne
  have h1 : revL L' ⊆ K := fun w hw => by simpa using hsub hw
  have h2 : revL L' ≠ K := by
    intro h; apply hne; rw [← h, revL_revL]
  have := hK (revL L') (revL_isLang hL') (by simpa using h0') h1 h2
  rwa [htop_revL, ← htop_revL K] at this

/-- **Theorem J.** An irreducible subshift with `J(1,m)` or `J(m,1)` is entropy minimal. -/
theorem entMin_J [MeasurableSpace α] [MeasurableSingletonClass α]
    (hqt : QuasTrow_EntMinSub α) (heb : CP_entbigger α)
    {L : Set (List α)} (hL : IsLang L) (hirr : Irreducible L) {m : ℕ}
    (hJ : Junction 1 m L ∨ Junction m 1 L) : EntropyMinimal L := by
  rcases hJ with hJ | hJ
  · exact entMin_J1 hqt heb hL hirr hJ
  · have := entropyMinimal_revL
      (entMin_J1 hqt heb (revL_isLang hL) (revL_irreducible hirr) (revL_junction hJ))
    rwa [revL_revL] at this

end AlmostSpecG2
