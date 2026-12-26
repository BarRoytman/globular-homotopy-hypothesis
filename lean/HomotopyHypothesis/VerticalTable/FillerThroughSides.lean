import HomotopyHypothesis.VerticalTable.Completing
import HomotopyHypothesis.VerticalTable.VerticalPair

/-!
# The filler through the vertical table and its sides

This file formalizes the end of the section "The vertical pair and the filler through the
vertical table" (`sec:verticaltable-filler`) up to its proposition: the filler
`F_Φ(X, S; w) = side(c, b, a)` of a marked generator through a cell `w` of the vertical table
(`def:filler-through`, `fillerThrough`) and the faces of the sides `a` and `c`. The agreement of
conjugates along two cells with the same proper faces (`lem:conjugate-same-faces`), which the proof
of `prop:filler-through` uses, is `Model.conjugateUpTo_congr_parallel`, in
`RelativeCylinder/ConjugateNatural.lean`. With
`ξ = ξ_S(φ_X)`, and `A` and `P` the conjugates of `Ψ(ξ)` and of `Ψ(θ(φ_X))` along `φ_X`
(`throughConj`), the proof of `prop:filler-through` (`FillerThrough.lean`) shows `a : A ⇒ ξ`
(`fillerThrough_bottom_src_tgt`), `b : A ⇒ P` (its first step) and `c : P ⇒ θ(φ_X)`
(`fillerThrough_outer_src_tgt`), and concludes by `lem:square` (a).

The corner `P` is formed from `Ψ(θ(φ_X))`; the introduction of the chapter writes it with `λ(θ_U(φ_X))`, the same
cell by `lem:vertical-homotopy` (b), which the proof for the side `c` uses. For the side `c` when `S` has a higher
mark, the proof applies `lem:conjugate-natural` to the completing homotopy `Υ`, the cell `Φ(X, B_S)` and the family `h`
of `fillerThrough`, which agrees with the images under `Υ` of the canonical cells of `J_{B_S}`. For the
side `a` when `ξ` lies outside the partial ends, the values `Ω̂(θ(y))` at the proper faces `y` of `φ_X` outside
`⟨⟨B_S⟩⟩` are defined because `Ω` is compatible at the faces of `ξ` (`thm:values-defined` (b)).

## Background

The morphism of presented extensions `ι : 𝒜 → E` out of a presented extension `𝒜` with an
admissible contraction `χ` has morphism of globular extensions `υ` and operations
`O^υ = extensionOps χ ι`; `relCyl O^υ S` is the chosen relative cylinder `J_S`, with bottom
`β` and top `θ` (`datum.bot`, `datum.top`) and datum `δ_{J_S}` (`pairDatum`); `O.identity Y z` is the identity
cell `1_z`; `E.output X` is the output `φ_X` of `X ∈ Gen_{T,n}`; `cellFace _ hi ε z` is `s_i(z)` or `t_i(z)`. For a
filler set `Φ` and a cylinder datum `d` of a pair of complexes, `value hΘ Φ d z` is `some` of the value `d̂(z)`
(`def:pair-values`) where it is defined and `none` elsewhere; `o.getD y` reads `o` with the default `y`. In
`RelativeCylinder/`: `canonicalConj hΘ Φ S ψ` is the canonical conjugate `ξ_S(ψ)` (`def:canonical-cells`);
`IsCompatibleAtFaces` is compatibility of a datum at a cell and at its faces (`def:pair-compatible`);
`IsFiller hΘ Φ X S x` says that `δ_{J_S}` is compatible at every proper face of `φ_X` outside `⟨⟨S⟩⟩` and its
faces, and that `x : ξ_S(φ_X) ⇒ θ(φ_X)` (`def:filler-relative`); `IsConsistent` says that each defined `Φ(X, S)`
is a filler of `(X, S)`; `DefinedAtFaces` is `def:defined-at-faces`. The partial conjugate
`conjugateUpTo O W A Y hnb w x h j hj` is `x^{h,w}_{<j}` (`def:conjugate-along`), along a cell `w` of a globular
set `W` relative to a sub-presheaf `A`, here the underlying globular set `globCells` of a model and the
sub-presheaf `globSub` of a submodel. The pair `(J_S, E^L_S)` of partial ends is
`(relCyl O S).partialEndsPair hE` (`RelativeCylinder/PartialEnds.lean`), and `Mem z` says that `z`
lies in them (`def:partial-ends`). In this folder: `DefinedAtOccurrences` is `def:defined-at-occurrences`; `S.HasHigherMark` says that some mark of `S` has
dimension greater than `ℓ(S)` (`def:higher-mark`), and then `S.enlargedMarking h` is the marking with the cells of
`S.enlarged = B_S`; `tableSubmodel E.ext T V` is `⟨⟨V⟩⟩`; `S.verticalTable` is `U_S`; `unfold`, `fold`,
`verticalHomotopy` and `straighteningHomotopy` are `Γ`, `λ`, `Ψ = λ ∘ Γ` and `Ω`; and
`FillsVerticalPair hΘ hA χ ι Φ X S w` says that `w : Γ(ξ) ⇒ Γ(θ(φ_X))` (`def:vertical-pair`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular.FillerSet

open CategoryTheory Model VerticalTable

variable {Θ : GlobularExtension}

/-- **The filler through a cell of the vertical table** (blueprint `def:filler-through`). Let
`Θ` be a globular completion, `𝒜` a presented extension over `Θ` whose generators have the dimension
property, `χ` an admissible contraction of `𝒜`, `E` a presented extension over `Θ`, `ι : 𝒜 → E` a
morphism of presented extensions, `Φ` a filler set on `E` for `O^υ`, `X ∈ Gen_{T,n}`, `S` a marking
of `T`, and `w` an `(n+2)`-cell of `D^{U_S}`. With `ξ = ξ_S(φ_X)`, put `a = Ω̂(ξ)`,
`c = Ω̂(θ(φ_X))`, and `h(y) = Ω̂(θ(y))` for the cells `y` of `D^T` outside `⟨⟨B_S⟩⟩` of dimension at
most `n`, each replaced by an identity cell where the value is not defined. With
`b = λ(w)^{h,φ_X}_{<n+1}`, the conjugate along `φ_X` relative to `⟨⟨B_S⟩⟩`, the filler of `(X, S)`
through `w` is the `(n+2)`-cell `F_Φ(X, S; w) = side(c, b, a) = (c ∗_{n+1} b) ∗_{n+1} a⁻¹` of `J_S`. -/
noncomputable def fillerThrough (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
    (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True))
    (χ : AdmissibleContraction 𝓐.ext) (ι : PresentedExt.Hom 𝓐 E)
    (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) {T : Table} {n : Nat} (X : E.Gen T n)
    (S : T.Marking) (w : (tableRep E.ext S.verticalTable).val.Cell (n + 2)) :
    (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.Cell (n + 2) :=
  (AraCoherator.extensionOps χ ι).fourthSide _
    ((value hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S)
        ((relCyl (AraCoherator.extensionOps χ ι) S).datum.top.app _ (E.output X))).getD
      ((AraCoherator.extensionOps χ ι).identity _
        ((relCyl (AraCoherator.extensionOps χ ι) S).datum.top.app _ (E.output X))))
    (some (conjugateUpTo (AraCoherator.extensionOps χ ι) (globCells (tableRep E.ext T).val)
      (globSub (tableSubmodel E.ext T S.enlarged)) (relCyl (AraCoherator.extensionOps χ ι) S).cx.model
      (Nat.le_succ (n + 1)) (E.output X) ((fold (AraCoherator.extensionOps χ ι) S).app _ w)
      (fun _ _ y _ => (value hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S)
          ((relCyl (AraCoherator.extensionOps χ ι) S).datum.top.app _ y)).getD
        ((AraCoherator.extensionOps χ ι).identity _
          ((relCyl (AraCoherator.extensionOps χ ι) S).datum.top.app _ y)))
      (n + 1) (Nat.le_refl _)))
    ((value hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S) (canonicalConj hΘ Φ S (E.output X))).getD
      ((AraCoherator.extensionOps χ ι).identity _ (canonicalConj hΘ Φ S (E.output X))))

/-- The case of `lem:square` (a) with the side `b` present: if `s(b) = s(a)` and `t(b) = s(c)`, then
`side(c, b, a)` runs from `t(a)` to `t(c)`. -/
theorem fourthSide_some_src_tgt {E' : GlobularExtension} (O : CompositionOps E') (Y : Mod E') {n : Nat}
    {c b a : Y.val.Cell (n + 1)} (h₁ : Y.val.src b = Y.val.src a) (h₂ : Y.val.tgt b = Y.val.src c) :
    Y.val.src (O.fourthSide Y c (some b) a) = Y.val.tgt a ∧ Y.val.tgt (O.fourthSide Y c (some b) a) = Y.val.tgt c :=
  O.fourthSide_src_tgt Y (fun b' he => by
      have hb := Option.some.inj he
      subst hb
      exact ⟨h₁, h₂⟩)
    (fun hn => False.elim (Option.some_ne_none _ hn))

/-- A defined optional value reads the same with two different defaults. It shows that the identity cells
standing in for undefined values are not read. -/
theorem getD_eq_getD_of_isSome {α : Type} {o : Option α} (h : o.isSome) (d d' : α) : o.getD d = o.getD d' := by
  cases o with
  | none => exact absurd h Bool.false_ne_true
  | some a => rfl

section

variable (hΘ : IsCompletion Θ) {𝓐 E : PresentedExt Θ}
  (hA : 𝓐.HasDimensionProperty (fun _ _ _ => True)) (χ : AdmissibleContraction 𝓐.ext)
  (ι : PresentedExt.Hom 𝓐 E)
  (Φ : FillerSet E (AraCoherator.extensionOps χ ι)) {T : Table} {n : Nat} (X : E.Gen T n) (S : T.Marking)

/-- The conjugate `x^{h,φ_X}_{<n+1}` of a cell `x` of `J_S` of dimension at least `n + 1` along `φ_X`, relative to
`⟨⟨B_S⟩⟩`, by the family `h` of `fillerThrough`. It forms the side `b` and the corners `A` and `P` of the square. -/
noncomputable def throughConj {b : Nat} (hnb : n + 1 ≤ b)
    (x : (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.Cell b) :
    (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.Cell b :=
  conjugateUpTo (AraCoherator.extensionOps χ ι) (globCells (tableRep E.ext T).val)
    (globSub (tableSubmodel E.ext T S.enlarged)) (relCyl (AraCoherator.extensionOps χ ι) S).cx.model hnb
    (E.output X) x
    (fun _ _ y _ => (value hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S)
        ((relCyl (AraCoherator.extensionOps χ ι) S).datum.top.app _ y)).getD
      ((AraCoherator.extensionOps χ ι).identity _
        ((relCyl (AraCoherator.extensionOps χ ι) S).datum.top.app _ y)))
    (n + 1) (Nat.le_refl _)

/-- If `S` has no higher mark, every cell of `D^T` lies in `⟨⟨B_S⟩⟩`: every cell of `[T]` lies in `B_S`
(`lem:marking-enlarged-full` (a)), which generate `D^T` (`lem:table-representable-free`, `lem:free-on-generated`). -/
theorem mem_tableSubmodel_enlarged_of_not_hasHigherMark (h : ¬ S.HasHigherMark) {k : Nat}
    (z : (tableRep E.ext T).val.Cell k) : (tableSubmodel E.ext T S.enlarged).mem _ z := by
  have hdim : ∀ (m : Nat) (x : T.Cells m), S.IsMark x → m = S.leastDim := fun m x hx =>
    Nat.le_antisymm (Nat.not_lt.mp (fun hlt => h ⟨m, x, hx, hlt⟩)) (S.leastDim_le_of_isMark hx)
  refine (isFreeOn_tableRep E.ext T).mem_of_isClosedUnderAmalgamation
    ((tableRepComplex E.ext T).pres.isClosedUnderAmalgamation_submodelOn _) (fun m e => ?_) _ z
  exact mem_tableSubmodel_of_mem E.ext T _ e (S.mem_enlarged_of_forall_isMark_dim_eq hdim m e)

/-- The side `c` in the proof of `prop:filler-through`. Suppose that `Φ` is consistent and defined at the faces of
`(J_S, E^L_S)`, and that `Φ` is defined at `(X, B_S)` if `S` has a higher mark. Then the side `c` of
`fillerThrough` runs from `P = Ψ(θ(φ_X))^{h,φ_X}_{<n+1}` to `θ(φ_X)`. -/
theorem fillerThrough_outer_src_tgt (hΦ : IsConsistent hΘ Φ)
    (hdef : DefinedAtFaces hΘ Φ
      ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ)))
    (hB : ∀ h : S.HasHigherMark, (Φ.val X (S.enlargedMarking h)).isSome) :
    (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.src
        ((value hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S)
            ((relCyl (AraCoherator.extensionOps χ ι) S).datum.top.app _ (E.output X))).getD
          ((AraCoherator.extensionOps χ ι).identity _
            ((relCyl (AraCoherator.extensionOps χ ι) S).datum.top.app _ (E.output X))))
      = throughConj hΘ hA χ ι Φ X S (Nat.le_refl (n + 1))
          ((verticalHomotopy hΘ hA χ ι S).app _
            ((relCyl (AraCoherator.extensionOps χ ι) S).datum.top.app _ (E.output X))) ∧
    (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.tgt
        ((value hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S)
            ((relCyl (AraCoherator.extensionOps χ ι) S).datum.top.app _ (E.output X))).getD
          ((AraCoherator.extensionOps χ ι).identity _
            ((relCyl (AraCoherator.extensionOps χ ι) S).datum.top.app _ (E.output X))))
      = (relCyl (AraCoherator.extensionOps χ ι) S).datum.top.app _ (E.output X) := by
  cases Classical.em S.HasHigherMark with
  | inl h =>
    -- Step 1: with a higher mark, `c = Υ(x)` for the filler `x = Φ(X, B_S)` (`lem:completing-homotopy` (c)).
    refine Exists.elim (exists_eq_some_of_isSome (hB h)) (fun x hx => ?_)
    rw [(value_completingHomotopy hΘ hA χ ι Φ hΦ S hdef h (E.output X) (canonicalCell_output hΘ Φ X _ x hx)).2]
    have hfill := hΦ X (S.enlargedMarking h) x hx
    have hbt := completingHomotopy_bot_top hΘ hA χ ι Φ hΦ S hdef h
    refine ⟨?_, ?_⟩
    · -- Step 2: `s(Υ(x)) = Υ(ξ_{B_S}(φ_X))` is the conjugate of `Υ(β(φ_X)) = λ(θ_U(φ_X)) = Ψ(θ(φ_X))` along `φ_X`
      -- by the family `h` of `fillerThrough` (`lem:conjugate-natural`, `lem:completing-homotopy` (a),
      -- `lem:vertical-homotopy` (b)); here `β` is the bottom of `J_{B_S}`. Its hypothesis (iii): at a proper face
      -- `y` of `φ_X` outside `⟨⟨B_S⟩⟩` the canonical cell `μ^{B_S}_y = m` is defined, since `Φ(X, B_S)` is a
      -- filler, and `h(y) = Ω̂(θ(y)) = Υ(m)` (`lem:completing-homotopy` (c)).
      have hsrc := Eq.trans (Presheaf.map_src (completingHomotopy hΘ hA χ ι Φ hΦ S hdef h) x).symm
        (congrArg ((completingHomotopy hΘ hA χ ι Φ hΦ S hdef h).app _) hfill.2.1)
      have hmap := map_conjugateUpTo (O := AraCoherator.extensionOps χ ι)
        (completingHomotopy hΘ hA χ ι Φ hΦ S hdef h)
        (f₀ := (PresheafHom.restrictAlong E.ext.incl
          (relCyl (AraCoherator.extensionOps χ ι) (S.enlargedMarking h)).datum.bot).app)
        (f₁ := (PresheafHom.restrictAlong E.ext.incl
          (relCyl (AraCoherator.extensionOps χ ι) (S.enlargedMarking h)).datum.top).app)
        (fun _ _ hv => (relCyl (AraCoherator.extensionOps χ ι) (S.enlargedMarking h)).datum.agree_tableSubmodel hv)
        (Nat.le_refl (n + 1)) (Nat.le_refl (n + 1)) (E.output X)
        (fun k hk ε hv => Exists.elim ((hfill.1 k hk ε hv).1 hv) (fun _ hw => hw.2))
        ((relCyl (AraCoherator.extensionOps χ ι) (S.enlargedMarking h)).datum.bot.app _ (E.output X))
        (fun i hi ε => (cellFace_map (relCyl (AraCoherator.extensionOps χ ι) (S.enlargedMarking h)).datum.bot
          hi ε (E.output X)).symm)
        (h' := fun _ _ y _ => (value hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S)
            ((relCyl (AraCoherator.extensionOps χ ι) S).datum.top.app _ y)).getD
          ((AraCoherator.extensionOps χ ι).identity _
            ((relCyl (AraCoherator.extensionOps χ ι) S).datum.top.app _ y)))
        (fun k hk ε hv => Exists.elim ((hfill.1 k hk ε hv).1 hv) (fun m hm =>
          Eq.trans (congrArg (fun o => Option.getD o _) (value_completingHomotopy hΘ hA χ ι Φ hΦ S hdef h _ hm.1).2)
            (congrArg (fun o => (completingHomotopy hΘ hA χ ι Φ hΦ S hdef h).app _ (Option.getD o _)) hm.1).symm))
        (n + 1) (Nat.le_refl _)
      have hβ : (completingHomotopy hΘ hA χ ι Φ hΦ S hdef h).app _
            ((relCyl (AraCoherator.extensionOps χ ι) (S.enlargedMarking h)).datum.bot.app _ (E.output X))
          = (verticalHomotopy hΘ hA χ ι S).app _ ((relCyl (AraCoherator.extensionOps χ ι) S).datum.top.app _ (E.output X)) :=
        Eq.trans (PresheafHom.congr_app hbt.1 _ (E.output X))
          (PresheafHom.congr_app (verticalHomotopy_comp_top hΘ hA χ ι S) _ (E.output X)).symm
      exact Eq.trans hsrc (Eq.trans hmap (congrArg (fun y => conjugateUpTo _ _ _ _ _ _ y _ _ _) hβ))
    · -- Step 3: `t(Υ(x)) = Υ(θ(φ_X)) = θ(φ_X)`, the first `θ` the top of `J_{B_S}` (`lem:completing-homotopy` (a)).
      exact Eq.trans (Presheaf.map_tgt (completingHomotopy hΘ hA χ ι Φ hΦ S hdef h) x).symm
        (Eq.trans (congrArg ((completingHomotopy hΘ hA χ ι Φ hΦ S hdef h).app _) hfill.2.2)
          (PresheafHom.congr_app hbt.2 _ (E.output X)))
  | inr h =>
    -- Step 4: without a higher mark, `φ_X` lies in `⟨⟨B_S⟩⟩`, so `θ(φ_X)` lies in the partial ends
    -- (`lem:partial-ends` (a)): `c = 1_{θ(φ_X)}` (`lem:pair-values-unfold` (a)), `Ψ(θ(φ_X)) = θ(φ_X)`
    -- (`lem:vertical-homotopy` (c)), and the conjugate leaves it unchanged (`lem:conjugate-in-sub`).
    have hall := mem_tableSubmodel_enlarged_of_not_hasHigherMark (E := E) S h (E.output X)
    have hmem := ((mem_partialEnds_top_iff_mem hΘ E (AraCoherator.extensionOps χ ι) S (E.output X)).1).2 hall
    rw [value_of_mem hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S) hmem]
    have hid := (AraCoherator.extensionOps χ ι).identity_src_tgt _
      ((relCyl (AraCoherator.extensionOps χ ι) S).datum.top.app _ (E.output X))
    have hconj : throughConj hΘ hA χ ι Φ X S (Nat.le_refl (n + 1))
          ((verticalHomotopy hΘ hA χ ι S).app _ ((relCyl (AraCoherator.extensionOps χ ι) S).datum.top.app _ (E.output X)))
        = (verticalHomotopy hΘ hA χ ι S).app _ ((relCyl (AraCoherator.extensionOps χ ι) S).datum.top.app _ (E.output X)) :=
      conjugateUpTo_of_mem _ _ hall _ _ _ _
    exact ⟨Eq.trans hid.1 (Eq.trans hconj (verticalHomotopy_of_mem_partialEnds hΘ hA χ ι S _ hmem)).symm, hid.2⟩

/-- The side `a` in the proof of `prop:filler-through`. Suppose that `Φ` is consistent and defined at the faces of
`(J_S, E^L_S)`, that `δ_{J_S}` is compatible at each proper face of `φ_X` outside `⟨⟨S⟩⟩` and at its faces, and
that `Φ` is defined at the occurrences of `ξ = ξ_S(φ_X)` if `ξ` lies outside the partial ends. Then the side `a`
of `fillerThrough` runs from `A = Ψ(ξ)^{h,φ_X}_{<n+1}` to `ξ`. -/
theorem fillerThrough_bottom_src_tgt (hΦ : IsConsistent hΘ Φ)
    (hdef : DefinedAtFaces hΘ Φ
      ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ)))
    (hc : ∀ (i : Nat) (hi : i < n + 1) (ε : Globe.Face),
      ¬ (tableSubmodel E.ext T S.cells).mem _ (cellFace _ hi ε (E.output X)) →
        IsCompatibleAtFaces hΘ Φ (relCyl (AraCoherator.extensionOps χ ι) S).pairDatum
          (cellFace _ hi ε (E.output X)))
    (hξ : ¬ ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ)).Mem
        (canonicalConj hΘ Φ S (E.output X)) →
      DefinedAtOccurrences hΘ Φ
        ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ))
        (canonicalConj hΘ Φ S (E.output X))) :
    (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.src
        ((value hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S) (canonicalConj hΘ Φ S (E.output X))).getD
          ((AraCoherator.extensionOps χ ι).identity _ (canonicalConj hΘ Φ S (E.output X))))
      = throughConj hΘ hA χ ι Φ X S (Nat.le_refl (n + 1))
          ((verticalHomotopy hΘ hA χ ι S).app _ (canonicalConj hΘ Φ S (E.output X))) ∧
    (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val.tgt
        ((value hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S) (canonicalConj hΘ Φ S (E.output X))).getD
          ((AraCoherator.extensionOps χ ι).identity _ (canonicalConj hΘ Φ S (E.output X))))
      = canonicalConj hΘ Φ S (E.output X) := by
  -- Step 1: the proper faces of `ξ` are the images under `θ` of those of `φ_X` (`lem:filler-faces` (a)), and
  -- `θ(z)` lies in the partial ends exactly when `z` lies in `⟨⟨B_S⟩⟩` (`lem:partial-ends` (a)).
  have hface : ∀ (i : Nat) (hi : i < n + 1) (ε : Globe.Face),
      cellFace (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val hi ε (canonicalConj hΘ Φ S (E.output X))
        = (relCyl (AraCoherator.extensionOps χ ι) S).datum.top.app _ (cellFace _ hi ε (E.output X)) :=
    fun i hi ε => cellFace_canonicalConj_output hΘ Φ X S hc hi ε
  have hp : ∀ (k : Nat) (v : (globCells (tableRep E.ext T).val).obj k),
      (globSub (tableSubmodel E.ext T S.enlarged)).mem k v ↔
        (globSub (((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ)).cx.pres.submodelOn
          ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ)).sub)).mem k
          ((PresheafHom.restrictAlong E.ext.incl (relCyl (AraCoherator.extensionOps χ ι) S).datum.top).app k v) :=
    fun _ v => ((mem_partialEnds_top_iff_mem hΘ E (AraCoherator.extensionOps χ ι) S v).1).symm
  -- Step 2: a proper face of `φ_X` lies in `⟨⟨B_S⟩⟩` when the corresponding face of `ξ` lies in the partial ends.
  have hmem : ∀ (k : Nat) (hk : k < n + 1) (ε : Globe.Face),
      ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ)).Mem
        (cellFace (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val hk ε (canonicalConj hΘ Φ S (E.output X))) →
      (globSub (tableSubmodel E.ext T S.enlarged)).mem k (gsFace (globCells (tableRep E.ext T).val) hk ε (E.output X)) := by
    intro k hk ε hm
    refine (hp k _).mpr ?_
    show ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ)).Mem
      ((relCyl (AraCoherator.extensionOps χ ι) S).datum.top.app _ (cellFace _ hk ε (E.output X)))
    rw [← hface k hk ε]
    exact hm
  cases Classical.em (((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ)).Mem
      (canonicalConj hΘ Φ S (E.output X))) with
  | inl hin =>
    -- Step 3: `ξ` in the partial ends: `a = 1_ξ` (`lem:pair-values-unfold` (a)), `Ψ(ξ) = ξ` (`lem:vertical-homotopy`
    -- (c)), and the faces of `ξ` lie in the partial ends, so by Step 2 the conjugate leaves `Ψ(ξ)` unchanged
    -- (`lem:conjugate-faces-in-sub`).
    rw [value_of_mem hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S) hin]
    have hid := (AraCoherator.extensionOps χ ι).identity_src_tgt _ (canonicalConj hΘ Φ S (E.output X))
    have hconj : throughConj hΘ hA χ ι Φ X S (Nat.le_refl (n + 1))
          ((verticalHomotopy hΘ hA χ ι S).app _ (canonicalConj hΘ Φ S (E.output X)))
        = (verticalHomotopy hΘ hA χ ι S).app _ (canonicalConj hΘ Φ S (E.output X)) :=
      conjugateUpTo_of_faces_mem _ _ _ _ _ (Nat.le_refl _) (fun j hj _ ε => hmem j hj ε
        ((((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ)).cx.pres.submodelOn
          ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ)).sub).restrict_mem _ hin))
        _ _
    exact ⟨Eq.trans hid.1 (Eq.trans hconj (verticalHomotopy_of_mem_partialEnds hΘ hA χ ι S _ hin)).symm, hid.2⟩
  | inr hout =>
    -- Step 4: `ξ` outside the partial ends: `Ω` is compatible (`prop:straightening`), so its value at `ξ` is
    -- defined and compatible at `ξ` and its faces (`thm:values-defined`), and `a : (Ψ(ξ))^{Ω̂} ⇒ ξ`.
    have hcomp := isCompatible_straighteningHomotopy hΘ hA χ ι Φ hΦ S hdef
    have hsome := (isSome_value_iff hΘ Φ hΦ (straighteningHomotopy hΘ hA χ ι Φ S) hcomp _ hout).mpr (hξ hout)
    have hfaces := isCompatibleAtFaces_of_isSome hΘ Φ hΦ (straighteningHomotopy hΘ hA χ ι Φ S) hcomp _ hsome
    refine Exists.elim (hfaces.1 hout) (fun v hv => ?_)
    have hgd := getD_eq_getD_of_isSome hsome
    refine ⟨Eq.trans (congrArg _ (hgd _ _)) (Eq.trans hv.2.1 ?_), Eq.trans (congrArg _ (hgd _ _)) hv.2.2⟩
    -- Step 5: the conjugate along `ξ` is the conjugate along `θ(φ_X)` (`lem:conjugate-same-faces`), which is the
    -- conjugate along `φ_X` relative to `⟨⟨B_S⟩⟩` by `y ↦ Ω̂(θ(y))` (`lem:conjugate-transport`).
    have h₁ := conjugateUpTo_congr_parallel (AraCoherator.extensionOps χ ι)
      (globCells (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val)
      (globSub (((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ)).cx.pres.submodelOn
        ((relCyl (AraCoherator.extensionOps χ ι) S).partialEndsPair (E.isCellular hΘ)).sub))
      (relCyl (AraCoherator.extensionOps χ ι) S).cx.model (Nat.le_refl (n + 1))
      (w' := (relCyl (AraCoherator.extensionOps χ ι) S).datum.top.app _ (E.output X))
      (fun i hi ε => Eq.trans (hface i hi ε)
        (cellFace_map (relCyl (AraCoherator.extensionOps χ ι) S).datum.top hi ε (E.output X)))
      ((verticalHomotopy hΘ hA χ ι S).app _ (canonicalConj hΘ Φ S (E.output X)))
      (fun _ _ z _ => (value hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S) z).getD
        ((AraCoherator.extensionOps χ ι).identity _ ((verticalHomotopy hΘ hA χ ι S).app _ z)))
      (n + 1) (Nat.le_refl _)
    have h₂ := conjugateUpTo_transport (O := AraCoherator.extensionOps χ ι)
      (PresheafHom.restrictAlong E.ext.incl (relCyl (AraCoherator.extensionOps χ ι) S).datum.top) hp
      (relCyl (AraCoherator.extensionOps χ ι) S).cx.model (Nat.le_refl (n + 1)) (E.output X)
      ((verticalHomotopy hΘ hA χ ι S).app _ (canonicalConj hΘ Φ S (E.output X)))
      (fun _ _ z _ => (value hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S) z).getD
        ((AraCoherator.extensionOps χ ι).identity _ ((verticalHomotopy hΘ hA χ ι S).app _ z)))
      (n + 1) (Nat.le_refl _)
    refine Eq.trans h₁ (Eq.trans h₂.symm (conjugateUpTo_congr _ _ _ _ (fun k hk ε hv => ?_) _ _))
    -- Step 6: at a proper face `y` of `φ_X` outside `⟨⟨B_S⟩⟩`, the cell `θ(y)` is a proper face of `ξ` outside the
    -- partial ends, where `Ω̂` is defined by Step 4; so this family agrees with `h` (`lem:conjugate-congr`).
    refine getD_eq_getD_of_isSome ?_ _ _
    have hy := fun hm => hv (hmem k hk ε hm)
    refine Exists.elim (hfaces.2 k hk ε hy) (fun m hm => ?_)
    have h' : (value hΘ Φ (straighteningHomotopy hΘ hA χ ι Φ S)
        (cellFace (relCyl (AraCoherator.extensionOps χ ι) S).cx.model.val hk ε
          (canonicalConj hΘ Φ S (E.output X)))).isSome := isSome_of_eq_some hm.1
    rw [hface k hk ε] at h'
    exact h'

end

end HomotopyHypothesis.Globular.FillerSet
