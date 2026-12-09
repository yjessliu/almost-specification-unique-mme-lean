import AlmostSpecG2.Localise
import AlmostSpecG2.EntMinCore

/-! # Theorem J, blocks: every word `b z` of the full-entropy subshift sits inside a core word
`κ z̃ δ ∈ G` with ONE free change (`z̃` differs from `z` in at most one place), and blocks are
concatenated with no further changes (through the markers of Lemma S). -/

set_option linter.unusedSectionVars false

namespace AlmostSpecG2

open Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Lemma B (blocks).** Setting: `J(1,m)`; `(a, b)` attains the global maximum of the least
total number of changes over `L × Y` (budgets `1` on the left, `m` on the right); `U, V` are
words of `L` (the markers of Lemma S); `o ∈ L`. For every `z` with `b z ∈ Y` there are `κ, z̃, δ`
of bounded lengths with `V κ z̃ δ U ∈ L`, `z̃` within one change of `z`, and three disjoint copies
of `o` in `δ`.

Proof: `P` carries two copies of `V` with `P a ∈ L`; `Q = ω R` where `ω` carries `m + 3` copies
of `o` and `R` carries `m + 1` copies of `U`. Localisation glues `P a` and `b z` touching only
`a, b`; one application of `J(1,m)` to `(P α β z, Q)` changes one letter on the left and at most
`m` on the right, so a copy of `V` in `P`, a copy of `U` in `R` and three copies of `o` in `ω`
survive. -/
theorem block_lemma {L Y : Set (List α)} (hL : IsLang L) (hirr : Irreducible L) {m : ℕ}
    (hJ : Junction 1 m L) (hYL : Y ⊆ L) {a b : List α} (ha : a ∈ L)
    (hN : NeedsR L 1 m a b (imaxR L Y 1 m)) {U V : List α} (hU : U ∈ L) (hV : V ∈ L)
    {o : List α} (ho : o ∈ L) :
    ∃ Kb Db : ℕ, ∀ z, b ++ z ∈ Y → ∃ κ z' δ : List α, κ.length < Kb ∧ δ.length < Db ∧
      z'.length = z.length ∧ ham z z' ≤ 1 ∧ HasCopies o 3 δ ∧ κ ++ z' ++ δ ∈ Gset L U V := by
  obtain ⟨ωV, hωV, hcV⟩ := many_copies hirr hV 1
  obtain ⟨t2, ht2⟩ := hirr ωV hωV a ha
  have hPc : HasCopies V 2 (ωV ++ t2) := hcV.append t2
  obtain ⟨ωo, hωo, hco⟩ := many_copies hirr ho (m + 2)
  obtain ⟨RU, hRU, hcU⟩ := many_copies hirr hU m
  obtain ⟨t3, ht3⟩ := hirr ωo hωo RU hRU
  have hQ : ωo ++ (t3 ++ RU) ∈ L := by simpa [List.append_assoc] using ht3
  have hRc : HasCopies U (m + 1) (t3 ++ RU) := hcU.prepend t3
  refine ⟨(ωV ++ t2).length + a.length + b.length + 1, (ωo ++ (t3 ++ RU)).length + 1,
    fun z hz => ?_⟩
  obtain ⟨α', β', hα', hβ', hℓ⟩ := localiseR hL hJ hYL hN ht2 hz
  obtain ⟨ℓ', Q', hℓl, hQl, hℓh, hQh, hmem⟩ := hJ _ hℓ _ hQ
  obtain ⟨P', XZ, rfl, hP'l, hXZl⟩ := exists_split_of_length (u₁ := ωV ++ t2)
    (u₂ := α' ++ β' ++ z) (w := ℓ') (by simp only [List.length_append] at hℓl ⊢; omega)
  obtain ⟨X', Z', rfl, hX'l, hZ'l⟩ := exists_split_of_length (u₁ := α' ++ β') (u₂ := z) (w := XZ)
    (by simp only [List.length_append] at hXZl ⊢; omega)
  have hℓh' : ham (ωV ++ t2) P' + (ham (α' ++ β') X' + ham z Z') ≤ 1 := by
    rw [show ωV ++ t2 ++ α' ++ β' ++ z = (ωV ++ t2) ++ ((α' ++ β') ++ z) by
      simp [List.append_assoc], ham_append _ _ hP'l.symm, ham_append _ _ hX'l.symm] at hℓh
    exact hℓh
  obtain ⟨W', R', rfl, hW'l, hR'l⟩ := exists_split_of_length (u₁ := ωo) (u₂ := t3 ++ RU) (w := Q')
    (by simpa using hQl)
  have hQh' : ham ωo W' + ham (t3 ++ RU) R' ≤ m := by
    rw [ham_append _ _ hW'l.symm] at hQh; exact hQh
  have hV1 : HasCopies V 1 P' := copies_survive 2 1 1 _ P' rfl hPc hP'l (by omega)
  obtain ⟨x1, x2, rfl, -⟩ := hV1
  have hU1 : HasCopies U 1 R' := copies_survive (m + 1) 1 m _ R' (by omega) hRc hR'l (by omega)
  obtain ⟨y1, y2, rfl, -⟩ := hU1
  have ho3 : HasCopies o 3 W' :=
    copies_survive (m + 2 + 1) 3 m ωo W' (by omega) hco hW'l (by omega)
  have hVs : V ++ (x2 ++ X' ++ Z' ++ (W' ++ y1)) ++ U ∈ L :=
    hL.factorial.mid (u := x1) (w := y2) (by simpa [List.append_assoc] using hmem)
  refine ⟨x2 ++ X', Z', W' ++ y1, ?_, ?_, hZ'l, by omega, ho3.append y1, ?_, hVs⟩
  · simp only [List.length_append] at hP'l hX'l ⊢
    omega
  · simp only [List.length_append] at hR'l hW'l ⊢
    omega
  · exact hL.factorial.mid (u := V) (w := U) hVs

/-! ### The glued word of a list of blocks -/

section GlueList

variable (τw : List α) (κf zf δf : List α → List α)

/-- `τ B(z₁) τ B(z₂) ⋯ τ B(z_k)` with `B(z) = κ(z) z̃(z) δ(z)`. -/
def gW : List (List α) → List α
  | [] => []
  | z :: zs => τw ++ (κf z ++ zf z ++ δf z) ++ gW zs

/-- The same word cut into gap/copy pairs: gap `δ(z_{j-1}) τ κ(z_j)`, copy `z̃(z_j)`; `d` is the
`δ` of the block in front. -/
def gOut : List α → List (List α) → List (List α × List α)
  | _, [] => []
  | d, z :: zs => (d ++ τw ++ κf z, zf z) :: gOut (δf z) zs

/-- The trailing `δ`. -/
def gLast : List α → List (List α) → List α
  | d, [] => d
  | _, z :: zs => gLast (δf z) zs

lemma gW_eq : ∀ (d : List α) (zs : List (List α)),
    d ++ gW τw κf zf δf zs = flat (gOut τw κf zf δf d zs) ++ gLast δf d zs
  | d, [] => by simp [gW, gOut, gLast, flat]
  | d, z :: zs => by
    have ih := gW_eq (δf z) zs
    have e : flat (gOut τw κf zf δf d (z :: zs)) =
        d ++ τw ++ κf z ++ zf z ++ flat (gOut τw κf zf δf (δf z) zs) := by
      simp [gOut, flat, List.append_assoc]
    rw [e]
    simp only [gW, gLast, List.append_assoc] at ih ⊢
    rw [ih]

lemma gW_mem {G : Set (List α)} (hcl : ∀ s₁ s₂, s₁ ∈ G → s₂ ∈ G → s₁ ++ τw ++ s₂ ∈ G) :
    ∀ (zs : List (List α)) (s : List α), s ∈ G → (∀ z ∈ zs, κf z ++ zf z ++ δf z ∈ G) →
      s ++ gW τw κf zf δf zs ∈ G
  | [], s, hs, _ => by simpa [gW] using hs
  | z :: zs, s, hs, hz => by
    have h1 := hcl s _ hs (hz z (by simp))
    have := gW_mem hcl zs _ h1 (fun z' hz' => hz z' (List.mem_cons_of_mem _ hz'))
    simpa [gW, List.append_assoc] using this

lemma gOut_good {o : List α} {k0 d0 : ℕ} :
    ∀ (zs : List (List α)), (∀ z ∈ zs, (κf z).length = k0 ∧ (δf z).length = d0 ∧
      (zf z).length = z.length ∧ ham z (zf z) ≤ 1 ∧ HasCopies o 3 (δf z)) →
    ∀ d : List α, d.length = d0 → HasCopies o 3 d →
      List.Forall₂ (Good o [] (d0 + τw.length + k0)) zs (gOut τw κf zf δf d zs)
  | [], _, _, _, _ => List.Forall₂.nil
  | z :: zs, hz, d, hd, hdc => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hz z (by simp)
    refine List.Forall₂.cons ⟨?_, ?_, h3, (show ham z (zf z) ≤ 2 by omega), by simpa using h4⟩
      (gOut_good zs (fun z' hz' => hz z' (List.mem_cons_of_mem _ hz')) (δf z) h2 h5)
    · simp [hd, h1]; omega
    · simpa [List.append_assoc] using hdc.append (τw ++ κf z)

end GlueList

end AlmostSpecG2
