import HomotopyHypothesis.Composites.Compose
import HomotopyHypothesis.Cellular.Identity

/-!
# Colimits of chains of relative cellular morphisms, and cellular targets

This file formalizes thm:rel-cellular-chain and cor:cellular-target of the section "Composites"
(`sec:composites`, chapter/composites/composites.tex) of the blueprint chapter "Composites of
relative cellular morphisms".

Let `c` be a chain `E = E_0 → E_1 → ⋯` of globular extensions whose steps `F_m : E_m → E_{m+1}`
are relative cellular, and let `d` be a colimit cocone under `c` in the category of globular
extensions, with vertex `L` and legs `λ_m` (the blueprint's `λ`). Then `λ_0 : E → L` is relative
cellular (`isRelativeCellular_leg_zero`, thm:rel-cellular-chain). Step 1 of the blueprint proof:
the rows `P_m` present the composites `F_{<m} : E → E_m` of the first `m` steps (`chainRow`): `P_0`
is the presentation of the identity of `E` by the constant tower (def:id-rel-cellular), and
`P_{m+1}` is the presentation of `F_{<m+1} = F_m ∘ F_{<m}` obtained by inserting a chosen
presentation of the step `F_m` into `P_m` above the threshold `m` (the construction that proves
thm:insert-rel-cellular). The comparisons `θ^m_n` between consecutive rows (`chainRowTheta`)
commute with the steps, carry the legs of `P_m`, followed by `F_m`, to the legs of `P_{m+1}`, and
are isomorphisms on the diagonal (`chainRowTheta_iso`). Step 2: the diagonal of the rows, with
`B_m = E_m`, `g_m = F_m` and the colimit cocone `ζ_m = λ_m`, presents `λ_0 ∘ F_{<0} = λ_0`
(lem:diagonal-presentation). As in the rest of the chapter, the colimit cocone is given, not
constructed (rem:union-lemma).

Finally, if `C` is cellular over a globular completion `Θ` and `F : C → D` is relative cellular,
then `D` is cellular over `Θ` (`IsCellularOver.of_isRelativeCellular`, cor:cellular-target (1)):
composing a relative cellular morphism `Θ → C` with `F` gives a relative cellular morphism `Θ → D`
(thm:rel-cellular-comp). Hence the target of a relative cellular morphism out of a cellular
extension is cellular (`IsCellular.of_isRelativeCellular`, cor:cellular-target (2)).

## Background

Recall from Prerequisites/Chain.lean that a chain `c : ChainFrom extCat E` of globular extensions
(def:chain) has objects `c.obj m` and steps `c.step m`, and that a cocone `d : c.CoconeAt L` with
legs `d.leg m` is a colimit cocone when `d.IsColimit` (def:chain-colimit). Recall from
Cellular/Tower.lean that `C` is cellular over `Θ` (`IsCellularOver Θ C`, def:cellular-over) when
`Θ` is a globular completion (def:completion) and some morphism `Θ → C` is relative cellular, and
that `C` is cellular (`IsCellular C`, def:cellular) when it is cellular over some globular
completion; and from Cellular/Identity.lean the presentation `relCellularId E` of the identity of
`E` by the constant tower of identities (def:id-rel-cellular).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

section ChainForm

variable {E : GlobularExtension} (c : ChainFrom extCat E)
  (hc : ∀ n : Nat, IsRelativeCellular (c.step n))

/-- The rows of Step 1 of the proof of blueprint thm:rel-cellular-chain. For a chain `c` of
globular extensions from `E` whose steps `F_m` are relative cellular, the presentations `P_m` of
the composites `F_{<m}` of the first `m` steps: `P_0` is the presentation of the identity of `E`
(def:id-rel-cellular), and `P_{m+1}` is the presentation of `F_m ∘ F_{<m}` built from `P_m` and a
chosen presentation of `F_m` with threshold `m`, by the construction that proves
thm:insert-rel-cellular. It has no blueprint node of its own. -/
noncomputable def chainRow : (m : Nat) → RelCellular (chainUpTo c m)
  | 0 => relCellularId E
  | m + 1 => (chainRow m).composeK (Classical.choice (hc m)) m

/-- The comparisons between consecutive rows, in Step 1 of the proof of blueprint
thm:rel-cellular-chain: the morphisms `θ^m_n : (P_m)_n → (P_{m+1})_n` from the presentation `P_m`
of `F_{<m}` to the presentation `P_{m+1}` of `F_m ∘ F_{<m}` given by thm:insert-rel-cellular. It
has no blueprint node of its own. -/
noncomputable def chainRowTheta (m n : Nat) :
    GlobularFunctor ((chainRow c hc m).tower.chain.obj n)
      ((chainRow c hc (m + 1)).tower.chain.obj n) :=
  (chainRow c hc m).composeKTheta (Classical.choice (hc m)) m n

/-- The comparisons on the diagonal are isomorphisms, in Step 1 of the proof of blueprint
thm:rel-cellular-chain: for every `n`, `θ^n_n : (P_n)_n → (P_{n+1})_n` is an isomorphism `e_n` of
the category of globular extensions, since `P_{n+1}` is built above the threshold `n`
(thm:insert-rel-cellular (3)). It has no blueprint node of its own. -/
theorem chainRowTheta_iso (n : Nat) :
    ∃ e : Iso (C := extCat) ((chainRow c hc n).tower.chain.obj n)
      ((chainRow c hc (n + 1)).tower.chain.obj n), e.hom = chainRowTheta c hc n n :=
  (chainRow c hc n).composeKTheta_iso (Classical.choice (hc n)) n n (Nat.le_refl n)

include hc in
/-- Colimits of chains of relative cellular morphisms (blueprint thm:rel-cellular-chain). Let `c`
be a chain `E = E_0 → E_1 → ⋯` of globular extensions whose every step `F_m : E_m → E_{m+1}` is
relative cellular (def:is-rel-cellular), and let `d` be a colimit cocone under `c` in the category
of globular extensions (def:chain-colimit), with vertex `L` and legs `λ_m`. Then the leg
`λ_0 : E → L` is relative cellular. -/
theorem isRelativeCellular_leg_zero {L : GlobularExtension} (d : c.CoconeAt L)
    (hd : d.IsColimit) : IsRelativeCellular (d.leg 0) :=
  ⟨RelCellular.diagonal (B := fun m => c.obj m) (f := fun m => chainUpTo c m) (chainRow c hc)
    (chainRowTheta c hc)
    (fun m n => (chainRow c hc m).composeKTheta_step (Classical.choice (hc m)) m n)
    (fun n => Classical.choose (chainRowTheta_iso c hc n))
    (fun m => d.leg m) (fun m => c.step m)
    (fun m n => ((chainRow c hc m).composeKTheta_leg (Classical.choice (hc m)) m n).symm)
    ((isChainColimit_iff d).mp hd)
    (fun n => (Classical.choose_spec (chainRowTheta_iso c hc n)).symm) (d.leg 0) rfl⟩

end ChainForm

/-- Cellular targets, part (1) (blueprint cor:cellular-target (1)). Let `F : C → D` be a relative
cellular morphism of globular extensions. If `C` is cellular over a globular extension `Θ`
(def:cellular-over), then `D` is cellular over `Θ`. The restatement in Composites/Main.lean is
`isCellularOver_of_isRelativeCellular`. -/
theorem IsCellularOver.of_isRelativeCellular {Θ C D : GlobularExtension} (hC : IsCellularOver Θ C)
    {F : GlobularFunctor C D} (hF : IsRelativeCellular F) : IsCellularOver Θ D :=
  ⟨hC.left, Exists.elim hC.right (fun G hG => ⟨GlobularFunctor.comp F G, hF.comp hG⟩)⟩

/-- Cellular targets, part (2) (blueprint cor:cellular-target (2)). Let `F : C → D` be a relative
cellular morphism of globular extensions. If `C` is cellular (def:cellular), then `D` is
cellular. -/
theorem IsCellular.of_isRelativeCellular {C D : GlobularExtension} (hC : IsCellular C)
    {F : GlobularFunctor C D} (hF : IsRelativeCellular F) : IsCellular D :=
  Exists.elim hC (fun Θ hΘ => ⟨Θ, hΘ.of_isRelativeCellular hF⟩)

end HomotopyHypothesis.Globular
