import HomotopyHypothesis.VerticalExtension.BoundsStart
import HomotopyHypothesis.VerticalExtension.FormalStraightening

/-!
# Bounds on the vertical pair and the filler through

This file holds three steps of the proof of `lem:vertical-bounds-step` (`Bounds.lean`) that hold for every presented
extension `E` with a morphism `υ : 𝓐 → E` (the Lean variable `ι`) from a presented extension `𝓐` with an admissible
contraction `χ`, an ancestry `α` of `E` over `𝓜` (the Lean variable `A`) with a level function `ρ` (the Lean variable
`lv`), and a filler set `Φ` on `E` for `𝒪^υ`: a generated cell `X[f]` with `f` formal is below `(g, generation(X) + 1)`
(`Ancestry.isBelow_generated_of_formalHom`), and so are the cells of the vertical pair (Step 2,
`Ancestry.isBelow_verticalPair`) and the filler through a cell of the vertical table (Step 4,
`Ancestry.isBelow_fillerThrough`). They have no blueprint node of their own. The notions are recalled in the module
docstring of `Bounds.lean`.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory Model

variable {Θ : GlobularExtension}

namespace VerticalExt

section Generic

variable {𝓜 E : PresentedExt Θ}

/-- For an ancestry `α` of `E` over `𝓜`, a generator `X ∈ Gen_{T,n}` of `E` with ancestor `g` and a formal morphism of
models `f : D^T → Z` into a complex `Z` over `E`, the generated cell `X[f]` is below `(g, generation(X) + 1)`. Steps 2
and 4 of the proof of `lem:vertical-bounds-step` use it for `X[θ_U]`, `θ(φ_X)` and `λ(φ_V)`. -/
theorem Ancestry.isBelow_generated_of_formalHom (hΘ : IsCompletion Θ)
    (lv : {T : Table} → {n : Nat} → 𝓜.Gen T n → Nat) (A : Ancestry 𝓜 E)
    {𝓐 : PresentedExt Θ} (ι : PresentedExt.Hom 𝓐 E) (Z : CellComplex E.ext) {T : Table} {n : Nat}
    (X : E.Gen T n) {T₀ : Table} {n₀ : Nat} (g : 𝓜.Gen T₀ n₀) (hg : A.ancestor X = some ⟨T₀, n₀, g⟩)
    (f : (modelCat E.ext).Hom (tableRep E.ext T) Z.model)
    (hf : VerticalExt.IsFormalHom ι (tableRepComplex E.ext T) f) :
    A.IsBelow lv ι g (A.generation X + 1) ⟨n + 1, E.generated X f⟩ := by
  intro T' n' W f' hocc
  cases (E.isSubterm_generated_iff hΘ Z X f (CellComplex.not_factors Z f) _).1 hocc with
  | inl heq =>
    -- Step 1: the occurrence is `X[f]`, whose generator is `X` (`thm:presented-normal-form`); condition (iii).
    have hinj := (E.nfMap_bijective hΘ Z).1 (a₁ := Sum.inr ⟨T', n', W, f'⟩) (a₂ := Sum.inr ⟨T, n, X, f⟩) heq
    cases hinj
    exact Or.inr (Or.inr ⟨hg, Nat.lt_succ_self _, hf⟩)
  | inr hm =>
    -- Step 2: an occurrence in a member `f(e)`, which is over the formal coherences as `f` is formal; condition (i).
    refine Exists.elim hm (fun k hk => Exists.elim hk (fun e he => ?_))
    exact Or.inl ((VerticalExt.isFormalHom_tableRep_iff ι f).1 hf k e T' n' W f' he)

/-- For an ancestry `α` of `E` over `𝓜` with bounded faces, a filler set `Φ` for `𝒪^υ` with formal fillers and bounded
fillers for `α`, a generator `X ∈ Gen_{T,n}` with ancestor `g` and a marking `S` of `T`, both cells `Γ(ξ_S(φ_X))` and
`X[θ_U]` of the vertical pair of `(X, S)` are below `(g, generation(X) + 1)` (`lem:vertical-bounds-step`, Step 2). -/
theorem Ancestry.isBelow_verticalPair (hΘ : IsCompletion Θ) (lv : {T : Table} → {n : Nat} → 𝓜.Gen T n → Nat)
    (A : Ancestry 𝓜 E) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ :
        AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) (hFaces : A.BoundedFaces lv ι)
    (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) (hF : VerticalExt.HasFormalFillers χ ι Φ)
    (hFillers : A.BoundedFillers lv χ ι Φ) {T : Table} {n : Nat} (X : E.Gen T n) {T₀ : Table} {n₀ : Nat}
    (g : 𝓜.Gen T₀ n₀) (hg : A.ancestor X = some ⟨T₀, n₀, g⟩) (S : T.Marking) :
    A.IsBelow lv ι g (A.generation X + 1) ⟨n + 1, (FillerSet.verticalPair hΘ hA χ ι Φ X S).1⟩ ∧
      A.IsBelow lv ι g (A.generation X + 1) ⟨n + 1, (FillerSet.verticalPair hΘ hA χ ι Φ X S).2⟩ := by
  have hfs := VerticalExt.isFormal_verticalMaps hΘ hA χ ι S
  constructor
  · -- Step 1: `ξ_S(φ_X)` is below the bound (`lem:below-canonical-conjugate` (b)), and `Γ` is formal.
    exact Ancestry.isBelow_app hΘ (Z := tableRepComplex E.ext S.verticalTable) (VerticalTable.unfold hΘ hA χ ι S)
      hfs.2.2.2.1 g _ _ (Ancestry.isBelow_canonicalConj hΘ lv A hA χ ι hFaces Φ hF hFillers X g hg S)
  · -- Step 2: the second cell is `X[θ_U]` (`lem:vertical-pair` (a)), with `θ_U` formal (`lem:formal-structure` (b)).
    rw [FillerSet.verticalPair_snd hΘ hA χ ι Φ X S]
    exact Ancestry.isBelow_generated_of_formalHom hΘ lv A ι (tableRepComplex E.ext S.verticalTable) X g hg _
      hfs.2.2.1

/-- For `α`, `Φ`, `X ∈ Gen_{T,n}` with ancestor `g` and `S` as in `isBelow_verticalPair`, and `V ∈ Gen_{U_S,n+1}` with
ancestor `g` and generation `generation(X) + 1`, the filler `F_Φ(X, S; φ_V)` through `φ_V` is below
`(g, generation(X) + 2)`: Step 4 of the proof of `lem:vertical-bounds-step`, used at the next stage for `σ_!Φ`. -/
theorem Ancestry.isBelow_fillerThrough (hΘ : IsCompletion Θ) (lv : {T : Table} → {n : Nat} → 𝓜.Gen T n → Nat)
    (A : Ancestry 𝓜 E) {𝓐 : PresentedExt Θ} (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ :
        AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E) (hFaces : A.BoundedFaces lv ι)
    (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) (hF : VerticalExt.HasFormalFillers χ ι Φ)
    (hFillers : A.BoundedFillers lv χ ι Φ) {T : Table} {n : Nat} (X : E.Gen T n) {T₀ : Table} {n₀ : Nat}
    (g : 𝓜.Gen T₀ n₀) (hg : A.ancestor X = some ⟨T₀, n₀, g⟩) (S : T.Marking)
    (V : E.Gen S.verticalTable (n + 1)) (hV : A.ancestor V = some ⟨T₀, n₀, g⟩)
    (hVg : A.generation V = A.generation X + 1) :
    A.IsBelow lv ι g (A.generation X + 2) ⟨n + 2, FillerSet.fillerThrough hΘ hA χ ι Φ X S (E.output V)⟩ := by
  have hfs := VerticalExt.isFormal_verticalMaps hΘ hA χ ι S
  have hZ := VerticalExt.hasFormalFaces_relCyl hΘ χ ι S
  have hΩ := VerticalExt.isFormalDatum_straighteningHomotopy hΘ hA χ ι Φ hF S
  have hops := Ancestry.isBelow_ops hΘ lv A χ ι hFaces (relCyl (AraCoherator.extensionOps χ ι) S).cx hZ g
    (A.generation X + 2)
  -- Step 1: at a cell below `(g, generation(X) + 1)`, the value of the formal `Ω` (`lem:formal-straightening`), or
  -- the identity cell replacing it, is below `(g, generation(X) + 2)` (`lem:below-values` (b), `lem:below-images` (b)).
  have hval : ∀ {k : Nat} (z : (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.Cell k),
      A.IsBelow lv ι g (A.generation X + 1) ⟨k, z⟩ →
        A.IsBelow lv ι g (A.generation X + 2) ⟨k + 1,
          (FillerSet.value hΘ Φ (FillerSet.straighteningHomotopy hΘ hA χ ι Φ S) z).getD
            ((AraCoherator.extensionOps χ ι).identity _ z)⟩ := by
    intro k z hz
    cases hv : FillerSet.value hΘ Φ (FillerSet.straighteningHomotopy hΘ hA χ ι Φ S) z with
    | none => exact hops.2.2.2 z (hz.mono (Nat.le_succ _))
    | some v =>
      exact Ancestry.isBelow_value hΘ lv A χ ι Φ hF hFillers (relCyl (AraCoherator.extensionOps χ ι) S).cx _ hΩ z hv
        g _ hz
  -- Step 2: `θ(φ_X) = X[θ]` is below `(g, generation(X) + 1)`, the top `θ` of the datum of `J_S` being formal.
  have hθ : A.IsBelow lv ι g (A.generation X + 1)
      ⟨n + 1, (relCyl (AraCoherator.extensionOps χ ι) S).datum.top.app _ (E.output X)⟩ :=
    Ancestry.isBelow_generated_of_formalHom hΘ lv A ι (relCyl (AraCoherator.extensionOps χ ι) S).cx X g hg _
      hfs.1.2.1
  -- Step 3: `ξ_S(φ_X)` is below `(g, generation(X) + 1)` (`lem:below-canonical-conjugate` (b)).
  have hξ := Ancestry.isBelow_canonicalConj hΘ lv A hA χ ι hFaces Φ hF hFillers X g hg S
  -- Step 4: `λ(φ_V) = V[λ]` is below `(g, generation(V) + 1) = (g, generation(X) + 2)`, the folding map being formal.
  have hfold : A.IsBelow lv ι g (A.generation X + 2)
      ⟨n + 2, (VerticalTable.fold (AraCoherator.extensionOps χ ι) S).app _ (E.output V)⟩ := by
    have h := Ancestry.isBelow_generated_of_formalHom hΘ lv A ι (relCyl (AraCoherator.extensionOps χ ι) S).cx
      V g hV (VerticalTable.fold (AraCoherator.extensionOps χ ι) S) hfs.2.2.2.2.1
    rw [hVg] at h
    exact h
  -- Step 5: the side `b`, the conjugate of `λ(φ_V)` along `φ_X` by the cells of Step 1 at `θ(y)`, for the proper faces
  -- `y` of `φ_X`, below `(g, generation(X))` by bounded faces (`lem:below-images` (b)(2), `lem:formal-morphisms` (a)).
  have hb := Ancestry.isBelow_conjugateUpTo_faces hΘ lv A χ ι hFaces (relCyl (AraCoherator.extensionOps χ ι) S).cx
    hZ g (A.generation X + 2) (globCells (tableRep E.ext T).val) (globSub (tableSubmodel E.ext T S.enlarged))
    (Nat.le_succ (n + 1)) (E.output X) _
    (fun _ _ y _ => (FillerSet.value hΘ Φ (FillerSet.straighteningHomotopy hΘ hA χ ι Φ S)
        ((relCyl (AraCoherator.extensionOps χ ι) S).datum.top.app _ y)).getD
      ((AraCoherator.extensionOps χ ι).identity _
        ((relCyl (AraCoherator.extensionOps χ ι) S).datum.top.app _ y))) hfold (fun k hk ε _ =>
      hval _ (Ancestry.IsBelow.mono
        (Ancestry.isBelow_app hΘ (Z' := tableRepComplex E.ext T)
          (Z := (relCyl (AraCoherator.extensionOps χ ι) S).cx)
          (relCyl (AraCoherator.extensionOps χ ι) S).datum.top hfs.1.2.1 g _ _ (hFaces X g hg k hk ε))
        (Nat.le_succ _))) (n + 1) (Nat.le_refl _)
  -- Step 6: `side(c, b, a)`, with `c` and `a` the cells of Step 1 at `θ(φ_X)` and `ξ_S(φ_X)` (`lem:below-squares` (a)).
  exact Ancestry.isBelow_fourthSide hΘ lv A χ ι hFaces (relCyl (AraCoherator.extensionOps χ ι) S).cx hZ g _ _ _ _
    (hval _ hθ) (fun b' hb' => by
      cases hb'
      exact hb) (hval _ hξ)

end Generic

end VerticalExt

end HomotopyHypothesis.Globular
