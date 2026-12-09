# Almost specification with two mistakes per word: entropy minimality and a unique measure of maximal entropy (Lean 4)

This repository contains a Lean 4 + Mathlib proof of three results about subshifts with
*almost specification*. The new combinatorial arguments are formalised in full. A small number of
published results from symbolic dynamics and ergodic theory are used as explicit, cited
hypotheses (see below). No `sorry`, no `native_decide`, no added axioms.

**Note (December 2026).** The folder [`note/`](note/) contains a mathematical note, [almost-specification-unique-mme.pdf](note/almost-specification-unique-mme.pdf), which proves more than is formalised here: almost specification with mistake function g ≤ 3 already forces a unique measure of maximal entropy, answering Climenhaga–Pavlov Question 1.3 for g ≤ 3 (Pavlov's g = 4 example shows the threshold is exact for constant mistake functions). The g ≤ 3 results are proved in the note and checked by AI referees; they are not yet formalised in this repository.

## The results in plain words

A subshift X over a finite alphabet has **almost specification with mistake function g**
(Pavlov; Climenhaga–Pavlov) if any finite list of words of X can be concatenated into a word of X
after changing each word w in at most g(|w|) places (the changed words still being words of X).
The **measure centre** X^ is the smallest subshift carrying every invariant measure. A subshift
is **entropy minimal** if every nonempty proper subshift has strictly smaller entropy.

- **Theorem E.** If X has almost specification with g(n) ≤ 2 for all n, then X^ is entropy
  minimal. Consequently every measure of maximal entropy of X gives positive mass to every
  cylinder of X^ (so no two measures of maximal entropy have disjoint supports).
- **Theorem U.** If X has almost specification with a bounded mistake function and X^ is
  entropy minimal, then X has exactly one measure of maximal entropy.
- **Corollary U2.** Almost specification with g(n) ≤ 2 (in particular g ≡ 2) implies that X has
  exactly one measure of maximal entropy (intrinsic ergodicity).

Context: Climenhaga and Pavlov (arXiv 1605.05354, Question 1.3) asked whether almost
specification with g ≡ 2 or g ≡ 3 guarantees intrinsic ergodicity. Corollary U2 gives "yes" for
g ≡ 2, from the cited results listed below. The case g ≡ 3 is not addressed.

## The statement

Everything the claims depend on is in [`AlmostSpecG2/Statement.lean`](AlmostSpecG2/Statement.lean),
which imports only Mathlib. A subshift is represented by its language, a set of words
`L : Set (List α)`:

```lean
/-- The language of a subshift: factorial and extendable to the left and to the right. -/
def IsLang (L : Set (List α)) : Prop :=
  Factorial L ∧ (∀ w ∈ L, ∃ a : α, a :: w ∈ L) ∧ (∀ w ∈ L, ∃ a : α, w ++ [a] ∈ L)

/-- Topological entropy `h(L) = inf_{n ≥ 1} (1/n) log #L_n`. -/
noncomputable def htop (L : Set (List α)) : ℝ :=
  ⨅ n : ℕ, Real.log (count L (n + 1)) / (n + 1)

def AlmostSpec (g : ℕ → ℕ) (L : Set (List α)) : Prop :=
  ∀ ws : List (List α), (∀ w ∈ ws, w ∈ L) →
    ∃ ws' : List (List α),
      List.Forall₂ (fun w w' => w' ∈ L ∧ w'.length = w.length ∧ ham w w' ≤ g w.length) ws ws' ∧
      ws'.flatten ∈ L

def EntropyMinimal (L : Set (List α)) : Prop :=
  ∀ L' : Set (List α), IsLang L' → [] ∈ L' → L' ⊆ L → L' ≠ L → htop L' < htop L

/-- `μ` is a shift-invariant probability measure on the subshift with language `L`. -/
def IsInvProb (L : Set (List α)) (μ : Measure (ℤ → α)) : Prop :=
  IsProbabilityMeasure μ ∧ MeasurePreserving shift μ μ ∧ μ (pts L)ᶜ = 0

/-- Measure-theoretic entropy `h(μ) = inf_{n ≥ 1} (1/n) H_n(μ)`. -/
noncomputable def hmu [Fintype α] (μ : Measure (ℤ → α)) : ℝ := ⨅ n : ℕ, Hn μ (n + 1) / (n + 1)

def IsMME [Fintype α] (L : Set (List α)) (μ : Measure (ℤ → α)) : Prop :=
  IsInvProb L μ ∧ hmu μ = htop L

def UniqueMME [Fintype α] (L : Set (List α)) : Prop := ∃! μ : Measure (ℤ → α), IsMME L μ

/-- The language of the measure centre: words of positive mass for some invariant measure. -/
def MC (L : Set (List α)) : Set (List α) := {w | ∃ μ, IsInvProb L μ ∧ μ (cyl w) ≠ 0}

def TheoremE : Prop :=
  CP_MeasureCentreAS α → CP_LASentmin α → QuasTrow_EntMinSub α → CP_entbigger α →
  ∀ L : Set (List α), IsLang L → ∀ g : ℕ → ℕ, (∀ n, g n ≤ 2) → AlmostSpec g L →
    EntropyMinimal (MC L)

def TheoremE_fullSupport : Prop :=
  CP_MeasureCentreAS α → CP_LASentmin α → QuasTrow_EntMinSub α → CP_entbigger α →
  VariationalPrinciple α →
  ∀ L : Set (List α), IsLang L → ∀ g : ℕ → ℕ, (∀ n, g n ≤ 2) → AlmostSpec g L →
    ∀ μ : Measure (ℤ → α), IsMME L μ → ∀ w ∈ MC L, μ (cyl w) ≠ 0

def TheoremU : Prop :=
  CP_MeasureCentreAS α → CP_entbigger α → VariationalPrinciple α → Climenhaga_general α →
  ∀ L : Set (List α), IsLang L → ∀ (g : ℕ → ℕ) (m : ℕ), (∀ n, g n ≤ m) → AlmostSpec g L →
    EntropyMinimal (MC L) → UniqueMME L

def CorollaryU2 : Prop :=
  CP_MeasureCentreAS α → CP_LASentmin α → QuasTrow_EntMinSub α → CP_entbigger α →
  VariationalPrinciple α → Climenhaga_general α →
  ∀ L : Set (List α), IsLang L → ∀ g : ℕ → ℕ, (∀ n, g n ≤ 2) → AlmostSpec g L →
    UniqueMME L
```

Here `α` is a finite alphabet (`[Fintype α] [DecidableEq α] [MeasurableSpace α]
[MeasurableSingletonClass α]`), `ham` is the Hamming distance, `pts L ⊆ ℤ → α` is the set of
points all of whose subwords lie in `L`, `cyl w` is the cylinder of `w` at position 0, and
`Hn μ n` is the entropy of the partition into cylinders of length `n`. The proofs are
`theoremE_proof`, `theoremE_fullSupport_proof`, `theoremU_proof` and `corollaryU2_proof` in
[`AlmostSpecG2/Main.lean`](AlmostSpecG2/Main.lean); [`Axioms.lean`](Axioms.lean) checks each
against its `Prop` by type.

Conventions. A subshift is the same thing as a language (`IsLang`); the nonempty subshifts are
those whose language contains the empty word, and the subshifts of X correspond to the
sub-languages of `L`. Entropy is defined as an infimum; for factorial languages (topological
entropy) and for invariant measures (the cylinder partition, which generates) the infimum equals
the usual limit by subadditivity. `MC L` is the language of the measure centre.
`AlmostSpec` quantifies over all finite lists of words including the empty list, so it includes
the statement that the subshift is nonempty. The side conditions on the mistake function in the
literature (g(n)/n → 0; positive and nondecreasing in Pavlov's paper) are not imposed; they hold
for g ≡ 2.

## The cited hypotheses in plain words

Each is a `def … : Prop` in `Statement.lean` with a citation in its docstring; none is an axiom.

| Name | Content | Source |
|---|---|---|
| `CP_MeasureCentreAS` | almost specification with constant mistake function m passes from X to the measure centre X^ | Climenhaga–Pavlov, arXiv 1605.05354v2, Theorem 4.2 (almost specification part) |
| `CP_LASentmin` | an irreducible subshift with *left* almost specification (only the left word is changed) for a constant mistake function is entropy minimal | Climenhaga–Pavlov, Theorem 3.8 |
| `QuasTrow_EntMinSub` | every nonempty subshift contains an entropy-minimal nonempty subshift of the same entropy | Quas–Trow, Prop. 2.8, as quoted in the proof of Climenhaga–Pavlov's Theorem 3.8 |
| `CP_entbigger` | for a factorial set D of words, the subshift X(D) of points with all subwords in D has the same entropy as D (and if X(D) is empty, D has bounded word lengths) | Climenhaga–Pavlov, Lemma 2.7 |
| `VariationalPrinciple` | every invariant measure has entropy at most the topological entropy, and a measure of maximal entropy exists | the variational principle (Walters, *An introduction to ergodic theory*, Thm. 8.6) and existence of a measure of maximal entropy by upper semicontinuity of entropy, both as stated in Climenhaga–Pavlov §2.2 |
| `Climenhaga_general` | Climenhaga's sufficient conditions for a unique measure of maximal entropy: (I) decomposition L = C^p G C^s, (II') summability of the counts of C^p and C^s weighted by e^{−nh}, (III) four-word specification in G with gluing words of a fixed length T ≥ 1, (IV') same-length specification in G with gluing words of a fixed length τ ≥ 1 | Climenhaga, arXiv 2507.18779, the general uniqueness theorem stated in §2 |

Numbering for Climenhaga–Pavlov is as in arXiv v2 (1605.05354v2); the definitions used are their
Definitions 2.11 (entropy minimal), 2.13 (almost specification) and 2.14 (left almost
specification). The docstrings in `Statement.lean` cite by the LaTeX labels of the arXiv
sources: `measure-center-2` = Theorem 4.2, `LASentmin` = Theorem 3.8, `entbigger` = Lemma 2.7
(Climenhaga–Pavlov), and `thm:general` = the general uniqueness theorem in §2 of Climenhaga's
paper (section numbering as in the arXiv version).

`Climenhaga_general` does not assume that the empty word is in G, and does not assume positive
entropy (the theorem uses neither). The requirements T ≥ 1, τ ≥ 1 and the summability form of
(II') only strengthen the hypotheses.

## What is not covered, and how to check

Not covered:
- The six cited results above are assumed, not proved. Lean checks that the claims follow from
  them; it cannot check that they are true as stated. A false cited statement would make a claim
  vacuous. Each one is a language-level transcription of a published theorem. Four were compared
  with the published text (the three Climenhaga–Pavlov statements and Climenhaga's theorem). The
  Quas–Trow proposition and the variational principle are stated as Climenhaga–Pavlov quote and
  use them (proof of their Theorem 3.8 and §2.2).
- The case g ≡ 3 (or larger) is not addressed.

What a reader takes on trust, besides the six cited results. These are standard facts (finite
alphabet and compactness), explained in comments but not formalised:
1. subshifts of A^ℤ correspond to languages (`IsLang`), and subshifts of X to sub-languages;
2. the infimum defining `htop` and `hmu` equals the usual limit, and `hmu` is the
   Kolmogorov–Sinai entropy;
3. `MC L` is the language of the measure centre (the closure of the union of the supports of
   invariant measures);
4. `core D` is the language of the subshift X(D).

Two technical points: the instances `[Fintype α] [MeasurableSingletonClass α]` make every subset
of the alphabet measurable, so `Measure (ℤ → α)` means a Borel measure on A^ℤ; and `htop` is only
meaningful for sets with words of every length (Lean's `log 0 = 0`), which is the only way it is
used.

`AlmostSpecG2/Sanity.lean` checks that the definitions are not empty or trivially satisfied:
the full shift on {0,1} is a language with almost specification, is irreducible, and has a
nonempty measure centre (a point mass at a fixed point is an invariant probability measure); the
language of the two constant sequences does **not** have almost specification with two changes
per word and is **not** entropy minimal; the language of one constant sequence is entropy minimal.
The sanity file has no example involving `IsMME`, `UniqueMME` or a computed `hmu`, and no example
where two changes are needed; those definitions are checked by reading only.

To check:

```sh
# needs elan (https://github.com/leanprover/elan)
lake exe cache get     # download prebuilt Mathlib
lake build
lake env lean Axioms.lean
```

The last command prints

    'AlmostSpecG2.theoremE_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
    'AlmostSpecG2.theoremE_fullSupport_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
    'AlmostSpecG2.theoremU_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
    'AlmostSpecG2.corollaryU2_proof' depends on axioms: [propext, Classical.choice, Quot.sound]

(and at most these for two sanity examples; `Lconst_not_AS` uses only `propext, Quot.sound`),
i.e. only Lean's three standard axioms.

## The proof in outline

**Theorem E.** Almost specification with g ≤ 2 passes to X^ (`CP_MeasureCentreAS`). X^ is
irreducible: by Poincaré recurrence every word u of X^ occurs in words of X^ with any number of
disjoint copies of u; gluing a word with three copies of u and one with three copies of v
changes at most two places in each, so a copy of u and a copy of v survive, giving u t v in X^.
So it suffices to show that an irreducible subshift with almost specification g ≡ 2 is entropy
minimal.
- If it has left almost specification with two changes, use `CP_LASentmin`.
- Otherwise there is a *left frame*: words u₀, x₀ such that no word within two changes of u₀ can
  be followed by x₀. Suppose some nonempty proper subshift Y has full entropy; by
  `QuasTrow_EntMinSub` we may take Y entropy minimal. Pick a word o of X not in Y.
- *Blocks and spacers.* Either some frame has its right word in Y, or every word of X can be
  repaired (with a globally maximal number of changes, chosen by a maximal-pair argument) to
  precede any word of Y. Either way we build, for each word y of Y beginning with a fixed
  nonempty word β, a block P(y) y of X, and a spacer c containing five disjoint copies of o and
  ending in u₀. Gluing spacer–block–spacer–block… with at most two changes per word, the frame
  forces at least one change in the first |P(y)| + |β| letters of each block.
- *Injectivity.* For blocks taken from 3-separated sets of words of Y (Pavlov's lemma: any set
  of words of length n contains a 3-separated subset of proportion at least 1/(4q²(n+1)), proved
  here with checksums), the glued word determines the list of blocks: the copies of o (not in Y)
  locate the spacers, and the forced changes cannot turn one block into another.
- *Counting.* Entropy minimality of Y gives, via `CP_entbigger`, that the words of Y avoiding β
  grow at a rate strictly below h. A convolution inequality then shows that
  Σ_n G_n e^{−nh}/n = ∞, where G_n counts the words of Y of length n starting with β. Hence one
  can choose a finite family F of blocks with Σ_{y∈F} e^{−h(|c|+|P|+|y|)} ≥ 2. Gluing k blocks
  injectively gives 2^k ≤ Σ_{n ≤ kΛ} #L_n e^{−nh}, which contradicts #L_n ≤ C e^{n(h+δ)}
  (Fekete) for small δ.

**Theorem E, measures.** If an MME μ gave mass 0 to a cylinder of X^, the words of positive
μ-mass would form a nonempty proper subshift of X^ carrying μ, of entropy at least h(μ) = h(X)
by the variational principle, contradicting entropy minimality.

**Theorem U.** Work on X^ (same MMEs and same entropy as X, by the variational principle; it
has almost specification with m changes and is irreducible as above). Choose a pair of nonempty
words a*, b* whose forced repair cost is globally maximal (Lemma S). Localisation of repairs
gives marker words U, V, U', V' with |U|, |U'| ≥ 1 such that pU ∈ L and Vq ∈ L imply
pU'V'q ∈ L. Let G be the words s with V s U ∈ L, C^p the words in which V occurs at most as a
suffix, and C^s the words in which U occurs at most as a prefix. Then (I) holds by cutting a word
just after the first occurrence of V and just before the last occurrence of U; (II') holds
because, apart from one letter, words of C^p (resp. C^s) avoid V (resp. U), and in an
entropy-minimal language the words avoiding a fixed word grow at a rate strictly below h
(`CP_entbigger`); (III) and (IV') follow from the marker property, with gluing words of fixed
length built from U', V'. `Climenhaga_general` gives the unique MME.

**Corollary U2** is Theorem E followed by Theorem U with m = 2.

| File | Content |
|---|---|
| `Statement.lean` | all definitions, cited hypotheses, the four claims (frozen) |
| `Words.lean` | Hamming distance, factorial sets, disjoint copies, word counts |
| `Entropy.lean` | entropy bounds, Fekete, the subshift X(D), exponential gap for words avoiding a word |
| `USpec.lean` | maximal pair (Lemma S), localisation, markers U, V, U', V' |
| `UConditions.lean` | C^p, G, C^s and Climenhaga's conditions (I), (II'), (III), (IV'); unique MME on an entropy-minimal irreducible language |
| `Separated.lean` | Pavlov's 3-separated subset lemma |
| `Glue.lean` | gluing spacers and blocks with forced changes |
| `Count.lean` | injectivity of gluing, weighted count, contradiction with Fekete |
| `Harmonic.lean` | convolution inequality, divergence of Σ G_n e^{−nh}/n |
| `EntMinCore.lean` | frames, blocks and spacers, entropy minimality (core of Theorem E) |
| `MeasureCentre.lean` | words of positive mass, the measure centre is a language, recurrence, irreducibility, transfer of MMEs |
| `Main.lean` | proofs of the four claims |
| `Sanity.lean` | non-vacuity checks |

## Notes on the proof

The Lean proof follows an informal argument for the same results that has been refereed but is
not published. It differs from that argument in the following ways.

- **Theorem E is proved by direct counting**, not by the Kac/Abramov return-block entropy
  identity (Downarowicz et al., arXiv 2007.14496). So that identity is not a hypothesis; instead
  Quas–Trow Prop. 2.8 is cited, and Pavlov's 3-separated subset lemma is proved. The frames are
  taken on the left, so the case without a frame is exactly Climenhaga–Pavlov's Theorem 3.8.
- **Irreducibility of X^ is proved directly** (Poincaré recurrence from Mathlib, then gluing), so
  only the almost-specification half of Climenhaga–Pavlov's Theorem 4.2 is cited.
- **The maximal pair in Theorem U is chosen nonempty**, so the markers are nonempty and the gluing
  lengths T, τ are at least 1.
- The measure consequence of Theorem E is proved for every measure of maximal entropy (not only
  ergodic ones). Theorem U is stated for any bounded mistake function g ≤ m and uses almost
  specification with constant m.
- Entropy is used only through word counts; entropy minimality is stated for languages.

## Use of generative AI

Proved by Claude agents (in a human-designed research program). The mathematical arguments were
developed and checked by AI agents (Anthropic Claude models), and this Lean formalisation was
written by a Claude agent in December 2026. Trust in the theorems, relative to the cited
hypotheses, rests on the Lean check above, which anyone can rerun.

## Author

Jessica Liu, CUNY Graduate Center.

## License

Apache License 2.0 (see `LICENSE`).
