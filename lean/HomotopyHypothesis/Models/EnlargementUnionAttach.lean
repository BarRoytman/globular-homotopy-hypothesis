import HomotopyHypothesis.Models.EnlargementUnion

/-!
# The steps of the union of a sequence of enlargements are attachments

This file formalizes part (1) of lem:presentation-union, in the section "Composites of relative
cell complexes" (`sec:models-flatten`, chapter/models/flatten.tex) of the blueprint chapter on
models. Parts (2) and (3) are in `Models/EnlargementUnionColimit.lean`.

The setting is that of `Models/EnlargementUnion.lean`: a chain `Z_0 → Z_1 → ⋯` with steps `j_i`,
a presentation `P^0` of `f_0 : X → Z_0`, and enlargements `P^{i+1}` of `P^i` along `j_i`, with
comparison morphisms `h^i_n : P^i_n → P^{i+1}_n`. The union `U` has stages `U_0 = X` and
`U_n = V_n`, the colimit of the stages `P^i_n`, with legs `v^i_n : P^i_n → U_n` and steps `s_n`.

The result (`uattach`) says that a colimit of nested attachments is the attachment of the union
of the families. Step `n` of `U` attaches the cells of `P^0` at step `n` and the new cells of
every enlargement at step `n`, pushed to `U_n`. Every `P^i` attaches at step `n` its own cells;
those of `P^{i+1}` are those of `P^i`, pushed along `h^i`, and the new cells of the `i`-th
enlargement, so the families are nested and their union is the family of the union.

The theorem lives in the namespace `RelCellComplex.Union`, with the setting
`Zobj Zstep f₀ P₀ ext` as explicit arguments.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Model

open CategoryTheory Globular

variable {E : GlobularExtension}

namespace RelCellComplex.Union

variable {X : Mod E} (Zobj : Nat → Mod E)
  (Zstep : (i : Nat) → (modelCat E).Hom (Zobj i) (Zobj (i + 1)))
  (f₀ : (modelCat E).Hom X (Zobj 0)) (P₀ : RelCellComplex f₀)
  (ext : (i : Nat) → (Q : RelCellComplex (unionMap Zobj Zstep f₀ i)) →
    Q.Enlargement (Zstep i))

/-- The steps of the union are attachments (blueprint lem:presentation-union, part (1)): step
`s_n` of the union `U` attaches the cells `ucellsNew n`, that is, the cells `v^0_{n+1}(c^0_{n,a})`
of `P^0` and the new cells `v^{i+1}_{n+1}(d^i_{n,b})` of every enlargement, to `U_n` along the
cell data `ucells n`, the sum of `v^0_n(K^0_n)` and of the new cell data `v^{i+1}_n(N^i_n)`.

Condition (1), boundaries: each such cell is the image of a cell attached by some `P^i`, whose
boundary is the image of its boundary datum, and the legs commute with the steps (`vleg_step`).
Condition (2), the universal property: for a model `W`, a morphism `g : U_n → W` and cells `z`
of `W` with the prescribed boundaries, step `n` of each `P^i` gives the unique extension
`g_i : P^i_{n+1} → W` of `g ∘ v^i_n` with the cells read off `z` (`urowCell`). The `g_i` are
compatible with the comparison morphisms, by that uniqueness, so they factor through the colimit
`U_{n+1}`. The factorization is unique since morphisms out of `U_n` and out of `U_{n+1}` are
determined by the legs (`IsChainColimit.hom_ext`, `vleg_isChainColimit`). -/
theorem uattach (n : Nat) :
    IsAttachment ((uchain Zobj Zstep f₀ P₀ ext).step n) (ucells Zobj Zstep f₀ P₀ ext n)
      (ucellsNew Zobj Zstep f₀ P₀ ext n) := by
  have hB := vleg_isChainColimit Zobj Zstep f₀ P₀ ext n
  have hB' := vleg_isChainColimit Zobj Zstep f₀ P₀ ext (n + 1)
  refine ⟨fun q => ?_, fun W h z hz => ?_⟩
  · -- Condition (1): boundaries of the attached cells.
    cases q with
    | inl b =>
      have hc := (P₀.attach n).bdry_cell b
      refine Eq.trans (Presheaf.bdryOf_map (vleg Zobj Zstep f₀ P₀ ext 0 (n + 1)) _ _).symm ?_
      refine Eq.trans
        (congrArg (Presheaf.Bdry.map (vleg Zobj Zstep f₀ P₀ ext 0 (n + 1)) _) hc) ?_
      refine Eq.trans (Presheaf.Bdry.map_comp (vleg Zobj Zstep f₀ P₀ ext 0 (n + 1))
        (P₀.chain.step n) _ _).symm ?_
      refine Eq.trans (congrArg (fun t => Presheaf.Bdry.map t _ ((P₀.cells n).bdry b))
        (vleg_step Zobj Zstep f₀ P₀ ext 0 n)) ?_
      exact Presheaf.Bdry.map_comp ((uchain Zobj Zstep f₀ P₀ ext).step n)
        (vleg Zobj Zstep f₀ P₀ ext 0 n) _ _
    | inr q =>
      have hc := ((ext q.1 (unionPres Zobj Zstep f₀ P₀ ext q.1)).attach n).bdry_cell (Sum.inr q.2)
      refine Eq.trans
        (Presheaf.bdryOf_map (vleg Zobj Zstep f₀ P₀ ext (q.1 + 1) (n + 1)) _ _).symm ?_
      refine Eq.trans (congrArg (Presheaf.Bdry.map (vleg Zobj Zstep f₀ P₀ ext (q.1 + 1) (n + 1)) _)
        hc) ?_
      refine Eq.trans (Presheaf.Bdry.map_comp (vleg Zobj Zstep f₀ P₀ ext (q.1 + 1) (n + 1))
        ((ext q.1 (unionPres Zobj Zstep f₀ P₀ ext q.1)).chain.step n) _ _).symm ?_
      refine Eq.trans (congrArg (fun t => Presheaf.Bdry.map t _
        (((ext q.1 (unionPres Zobj Zstep f₀ P₀ ext q.1)).new n).bdry q.2))
        (vleg_step Zobj Zstep f₀ P₀ ext (q.1 + 1) n)) ?_
      exact Presheaf.Bdry.map_comp ((uchain Zobj Zstep f₀ P₀ ext).step n)
        (vleg Zobj Zstep f₀ P₀ ext (q.1 + 1) n) _ _
  · -- Condition (2): the universal property, through each presentation and then the colimit.
    have hrow : ∀ (i : Nat) (x : ((unionPres Zobj Zstep f₀ P₀ ext i).cells n).Index),
        W.val.bdryOf _ (urowCell Zobj Zstep f₀ P₀ ext n z i x)
          = Presheaf.Bdry.map ((modelCat E).comp h (vleg Zobj Zstep f₀ P₀ ext i n)) _
              (((unionPres Zobj Zstep f₀ P₀ ext i).cells n).bdry x) := by
      intro i
      induction i with
      | zero =>
        intro x
        exact Eq.trans (hz (Sum.inl x))
          (Presheaf.Bdry.map_comp h (vleg Zobj Zstep f₀ P₀ ext 0 n) _ _).symm
      | succ j ih =>
        intro x
        cases x with
        | inl y =>
          refine Eq.trans (ih y) ?_
          refine Eq.trans (congrArg (fun t => Presheaf.Bdry.map ((modelCat E).comp h t) _
            (((unionPres Zobj Zstep f₀ P₀ ext j).cells n).bdry y)) (hB.leg_step j).symm) ?_
          exact Presheaf.Bdry.map_comp ((modelCat E).comp h (vleg Zobj Zstep f₀ P₀ ext (j + 1) n))
            (vhom Zobj Zstep f₀ P₀ ext j n) _ _
        | inr a =>
          exact Eq.trans (hz (Sum.inr ⟨j, a⟩))
            (Presheaf.Bdry.map_comp h (vleg Zobj Zstep f₀ P₀ ext (j + 1) n) _ _).symm
    have hu : ∀ i : Nat,
        ∃ g' : (modelCat E).Hom ((unionPres Zobj Zstep f₀ P₀ ext i).chain.next n) W,
        ((modelCat E).comp g' ((unionPres Zobj Zstep f₀ P₀ ext i).chain.step n)
            = (modelCat E).comp h (vleg Zobj Zstep f₀ P₀ ext i n) ∧
          ∀ x : ((unionPres Zobj Zstep f₀ P₀ ext i).cells n).Index,
            g'.app _ ((unionPres Zobj Zstep f₀ P₀ ext i).newCell n x)
              = urowCell Zobj Zstep f₀ P₀ ext n z i x) ∧
        ∀ g'' : (modelCat E).Hom ((unionPres Zobj Zstep f₀ P₀ ext i).chain.next n) W,
          ((modelCat E).comp g'' ((unionPres Zobj Zstep f₀ P₀ ext i).chain.step n)
              = (modelCat E).comp h (vleg Zobj Zstep f₀ P₀ ext i n) ∧
            ∀ x : ((unionPres Zobj Zstep f₀ P₀ ext i).cells n).Index,
              g''.app _ ((unionPres Zobj Zstep f₀ P₀ ext i).newCell n x)
                = urowCell Zobj Zstep f₀ P₀ ext n z i x) → g'' = g' :=
      fun i => ((unionPres Zobj Zstep f₀ P₀ ext i).attach n).universal W _
        (urowCell Zobj Zstep f₀ P₀ ext n z i) (hrow i)
    let g : (i : Nat) → (modelCat E).Hom ((unionPres Zobj Zstep f₀ P₀ ext i).chain.next n) W :=
      fun i => Classical.choose (hu i)
    have compat : ∀ i : Nat,
        (modelCat E).comp (g (i + 1)) (vhom Zobj Zstep f₀ P₀ ext i (n + 1)) = g i := by
      intro i
      refine (Classical.choose_spec (hu i)).right _ ⟨?_, fun x => ?_⟩
      · have hs := (ext i (unionPres Zobj Zstep f₀ P₀ ext i)).hom_step n
        refine Eq.trans (congrArg (fun t => (modelCat E).comp (g (i + 1)) t) hs) ?_
        refine Eq.trans (congrArg (fun t => (modelCat E).comp t (vhom Zobj Zstep f₀ P₀ ext i n))
          (Classical.choose_spec (hu (i + 1))).left.left) ?_
        exact congrArg (fun t => (modelCat E).comp h t) (hB.leg_step i)
      · exact (Classical.choose_spec (hu (i + 1))).left.right (Sum.inl x)
    have hrowm : ∀ (m'' : (modelCat E).Hom ((uchain Zobj Zstep f₀ P₀ ext).next n) W),
        (∀ q : (ucells Zobj Zstep f₀ P₀ ext n).Index,
            m''.app _ (ucellsNew Zobj Zstep f₀ P₀ ext n q) = z q) →
          ∀ (i : Nat) (x : ((unionPres Zobj Zstep f₀ P₀ ext i).cells n).Index),
            m''.app _ ((vleg Zobj Zstep f₀ P₀ ext i (n + 1)).app _
              ((unionPres Zobj Zstep f₀ P₀ ext i).newCell n x))
                = urowCell Zobj Zstep f₀ P₀ ext n z i x := by
      intro m'' hm'' i
      induction i with
      | zero => intro x; exact hm'' (Sum.inl x)
      | succ j ih =>
        intro x
        cases x with
        | inl y =>
          refine Eq.trans ?_ (ih y)
          exact congrArg (m''.app _)
            (congrArg (fun t : (modelCat E).Hom _ _ =>
              t.app _ ((unionPres Zobj Zstep f₀ P₀ ext j).newCell n y)) (hB'.leg_step j))
        | inr a => exact hm'' (Sum.inr ⟨j, a⟩)
    refine Exists.elim (hB'.desc W g compat)
      (fun m hm => ⟨m, ⟨?_, fun q => ?_⟩, fun m' hm' => ?_⟩)
    · refine hB.hom_ext W _ _ (fun i => ?_)
      refine Eq.trans (congrArg (fun t => (modelCat E).comp m t)
        (vleg_step Zobj Zstep f₀ P₀ ext i n).symm) ?_
      refine Eq.trans (congrArg (fun t => (modelCat E).comp t
        ((unionPres Zobj Zstep f₀ P₀ ext i).chain.step n)) (hm i)) ?_
      exact (Classical.choose_spec (hu i)).left.left
    · cases q with
      | inl b =>
        exact Eq.trans
          (congrArg (fun t : (modelCat E).Hom _ W => t.app _ (P₀.newCell n b)) (hm 0))
          ((Classical.choose_spec (hu 0)).left.right b)
      | inr q =>
        exact Eq.trans (congrArg (fun t : (modelCat E).Hom _ W =>
            t.app _ ((ext q.1 (unionPres Zobj Zstep f₀ P₀ ext q.1)).newCell n q.2)) (hm (q.1 + 1)))
          ((Classical.choose_spec (hu (q.1 + 1))).left.right (Sum.inr q.2))
    · refine hB'.hom_ext W _ _ (fun i => ?_)
      refine Eq.trans ?_ (hm i).symm
      refine (Classical.choose_spec (hu i)).right _ ⟨?_, fun x => hrowm m' hm'.right i x⟩
      refine Eq.trans (congrArg (fun t => (modelCat E).comp m' t)
        (vleg_step Zobj Zstep f₀ P₀ ext i n)) ?_
      exact congrArg (fun t => (modelCat E).comp t (vleg Zobj Zstep f₀ P₀ ext i n)) hm'.left

end RelCellComplex.Union

end HomotopyHypothesis.Model
