import HomotopyHypothesis.WeakStrict.Rectify
import HomotopyHypothesis.Globular.Correct
import HomotopyHypothesis.Cellular.Composite

/-!
# Colimits of cellular towers are weak colimits

This file formalizes the second part of the blueprint section "Strict implies weak"
(`sec:strict-weak`, chapter/weakstrict/strictweak.tex) of the chapter "Weak and strict":
`lem:strict-agreement`, `thm:strict-weak-colimit`, `lem:weak-colimit-strict` and the proof of
`cor:rel-cellular-weakly`. Strict implies weak for colimits of cellular towers, so relative
cellular morphisms are weakly relative cellular; and a weak colimit with a bijective bottom leg
is a colimit. The two parts of `cor:rel-cellular-weakly` are restated in WeakStrict/Main.lean.

Strict agreement along a chain (`comp_leg_eq_of_joined`). Let `E` be tabular, `c` an omega-chain
of globular extensions starting at `E` whose steps are surjective on objects, `d` a cocone over
`c` with vertex `L`, and `M, M' : L → W` morphisms with `M ∘ d_0 = M' ∘ d_0` and `M ∘ d_{n+1}`
joined to `M' ∘ d_{n+1}` for every `n`. Then `M ∘ d_n = M' ∘ d_n` for every `n`. (At `0` the two
are equal by hypothesis, so being joined there is not assumed.) The proof is by induction on
`n`. The stage `c_n` is tabular, as the image of `E` under the composite of the first `n`
steps, which is surjective on objects (`lem:tabular-of-obj-surjective`); `M ∘ d_{n+1}` and
`M' ∘ d_{n+1}` agree after the step `c_n → c_{n+1}`, which is surjective on objects, and they are
joined, so they are equal by rigidity (`lem:rigidity`).

Colimits of cellular towers are weak colimits (`isWeakColimit_cls`). Let `E` be tabular and `t` a
cellular tower from `E`. The classes of the legs of a colimit cocone `d` of `t` in the category of
globular extensions form a colimit cocone, in the category of globular extensions up to
two-cells, over the chain of the classes of the steps of `t`. Existence: a cocone `e` up to
two-cells is the class of a cocone of globular extensions with values in its vertex
(`lem:rectify`, with the identity for `P`), and the colimit property of `d` gives the mediating
morphism `m`. Uniqueness: let `m'` be a class with `m' ∘ [d_n] = e_n` for every `n`, and `M` a
representative of it. The bottom leg `d_0` is relative cellular, hence bijective on objects
(`thm:rel-cellular-bijective`); correcting `M` along it (`lem:correction`) gives `M''` joined to `M`
with `M'' ∘ d_0 = m ∘ d_0`; strict agreement gives `M'' ∘ d_n = m ∘ d_n` for every `n`, so
`M'' = m` by the colimit property, and `m' = [M] = [M''] = [m]`.

A weak colimit with a bijective bottom leg is a colimit (`isColimit_of_isWeakColimit_cls`). Let `E`
be tabular, `c` an omega-chain of globular extensions starting at `E` whose steps are surjective on
objects, and `d` a cocone over `c` whose bottom leg is bijective on objects. If the classes of the
legs of `d` form a weak colimit, then `d` is a colimit cocone of globular extensions. A cocone `μ`
of globular extensions gives a class `m` with `m ∘ [d_n] = [μ_n]` for every `n`; correcting a
representative of `m` along `d_0` gives `M'` with `M' ∘ d_0 = μ_0`, then `M' ∘ d_n = μ_n` for every
`n` by induction and rigidity, and the uniqueness of `M'` is rigidity along `d_0`.

Hence a relative cellular morphism out of a tabular globular extension is weakly relative
cellular (`IsRelativeCellular.isWeaklyRelCellular`, and `RelCellular.isWeaklyRelCellular` from a
presentation): the steps of a presentation adjoin their fillers up to two-cells
(`thm:strict-weak-filling`), and its colimit is a weak colimit. A cellular globular extension is
weakly cellular (`IsCellular.isWeaklyCellular`), since a globular completion is tabular
(`thm:completion-tabular`).

## Background

Recall from Globular/TableCocone.lean that `E` is tabular (`IsTabular E`, `def:tabular`) when every
object of `E` is a globular sum of some table. A morphism `F` of globular extensions is surjective
on objects when the object function `F.functor.obj` of its underlying functor is surjective, and
bijective on objects when it is moreover injective. Recall from Prerequisites/Chain.lean that a
chain `c : ChainFrom extCat E` of globular extensions (`def:chain`) has stages `c.obj n` and steps
`c.step n : c_n → c_{n+1}`, that a cocone `d : c.CoconeAt L` (`def:chain-cocone`) has legs
`d.leg n : c_n → L` with `d_{n+1} ∘ c.step n = d_n`, and that `d.IsColimit` (`def:chain-colimit`)
is its colimit property; the chain and the cocone of classes are `c.cls` and `d.cls`
(`def:class-functor`, Globular/ClassCat.lean), and a weak colimit (`def:weak-colimit`) is a colimit
cocone in the category of globular extensions up to two-cells. Recall from Cellular/Tower.lean the
cellular towers (`CellularTower`, `def:cellular-tower`), the presentations `RelCellular F`
(`def:rel-cellular`) with fields `tower`, `cocone`, `leg_zero` and `isColimit`, relative cellular
morphisms (`IsRelativeCellular`, `def:is-rel-cellular`) and cellular globular extensions
(`IsCellular`, `def:cellular`); and from Cellular/Composite.lean the composite `chainUpTo c n` of
the first `n` steps of a chain (`def:tower-composite`). The weak notions are those of
WeakStrict/Notions.lean.
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

/-! ### Strict agreement along a chain -/

/-- For a chain `c` of globular extensions starting at `E` whose steps are surjective on
objects, the composite `E → c_n` of the first `n` steps (`def:tower-composite`) is surjective on
objects for every `n`. No blueprint node of its own: it is a step of the proofs of
`lem:strict-agreement` and `lem:weak-colimit-strict`. -/
theorem chainUpTo_surjective {E : GlobularExtension} (c : ChainFrom extCat E)
    (hs : ∀ n : Nat, Function.Surjective (c.step n).functor.obj) :
    ∀ n : Nat, Function.Surjective (chainUpTo c n).functor.obj := by
  intro n
  induction n with
  | zero => exact fun b => ⟨b, rfl⟩
  | succ n ih =>
    intro b
    refine Exists.elim (hs n b) (fun b' hb' => Exists.elim (ih b') (fun a ha => ⟨a, ?_⟩))
    exact Eq.trans (congrArg (c.step n).functor.obj ha) hb'

/-- Let `E` be a tabular globular extension (`def:tabular`) and `c` a chain of globular
extensions starting at `E` whose steps are surjective on objects. Then every stage `c_n` is
tabular: it is the image of `E` under the composite of the first `n` steps, which is surjective
on objects (`lem:tabular-of-obj-surjective`). No blueprint node of its own: it is a step of the
proofs of `lem:strict-agreement` and `lem:weak-colimit-strict`. -/
theorem stage_isTabular {E : GlobularExtension} (hE : IsTabular E) (c : ChainFrom extCat E)
    (hs : ∀ n : Nat, Function.Surjective (c.step n).functor.obj) (n : Nat) :
    IsTabular (c.obj n) :=
  IsTabular.of_obj_surjective (chainUpTo_surjective c hs n) hE

/-- For a cellular tower `t` from a globular extension `E` (`def:cellular-tower`) and a natural
number `n`, the step `t_n → t_{n+1}` is surjective on objects, as it adjoins exactly a family of
fillers. No blueprint node of its own: it is the case of `lem:filling-bijective` used in the
proofs of `thm:strict-weak-colimit` and `thm:weak-strict`. -/
theorem CellularTower.step_surjective {E : GlobularExtension} (t : CellularTower E) (n : Nat) :
    Function.Surjective (t.chain.step n).functor.obj :=
  IsFilling.obj_surjective ⟨_, t.free n⟩

/-- **Strict agreement along a chain** (blueprint `lem:strict-agreement`). Let `E` be a
tabular globular extension (`def:tabular`), `c` a chain of globular extensions starting at `E`
whose steps are surjective on objects, `d` a cocone over `c` with vertex `L`
(`def:chain-cocone`), and `M, M' : L → W` morphisms of globular extensions with
`M ∘ d_0 = M' ∘ d_0` and with `M ∘ d_{n+1}` joined to `M' ∘ d_{n+1}` for every `n`. Then
`M ∘ d_n = M' ∘ d_n` for every `n`. The proof is by induction on `n`, by rigidity
(`lem:rigidity`) along the steps, out of the stages, which are tabular. -/
theorem comp_leg_eq_of_joined {E L W : GlobularExtension} (hE : IsTabular E)
    (c : ChainFrom extCat E) (hs : ∀ n : Nat, Function.Surjective (c.step n).functor.obj)
    (d : c.CoconeAt L) (M M' : GlobularFunctor L W)
    (h0 : GlobularFunctor.comp M (d.leg 0) = GlobularFunctor.comp M' (d.leg 0))
    (hJ : ∀ n : Nat, Joined (GlobularFunctor.comp M (d.leg (n + 1)))
      (GlobularFunctor.comp M' (d.leg (n + 1)))) :
    ∀ n : Nat, GlobularFunctor.comp M (d.leg n) = GlobularFunctor.comp M' (d.leg n) := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    refine eq_of_joined_of_comp_eq (stage_isTabular hE c hs n) (hs n) ?_ (hJ n)
    exact Eq.trans (congrArg (GlobularFunctor.comp M) (d.leg_step n))
      (Eq.trans ih (congrArg (GlobularFunctor.comp M') (d.leg_step n)).symm)

/-! ### Colimits of cellular towers are weak colimits -/

/-- **Colimits of cellular towers are weak colimits** (blueprint `thm:strict-weak-colimit`).
Let `E` be a tabular globular extension (`def:tabular`), `t` a cellular tower from `E`
(`def:cellular-tower`) and `d` a colimit cocone, with vertex `L`, over the chain of `t` in the
category of globular extensions (`def:chain-colimit`). Then the cocone of the classes `[d_n]` is a
colimit cocone, in the category of globular extensions up to two-cells, over the chain of the
classes of the steps of `t`: a weak colimit (`def:weak-colimit`). Existence comes from
rectification (`lem:rectify`) with the identity for `P`; uniqueness from correction along the
bottom leg (`lem:correction`) and strict agreement (`lem:strict-agreement`). -/
theorem isWeakColimit_cls {E L : GlobularExtension} (hE : IsTabular E) (t : CellularTower E)
    {d : t.chain.CoconeAt L} (hd : d.IsColimit) : IsWeakColimit d.cls := by
  intro W e
  -- Existence: rectify the cocone, with the identity of `W` for `P`.
  obtain ⟨r, _, hr⟩ := exists_rectified t (GlobularFunctor.id W) (reflectsFillers_id W) e
    (repLeg t e 0) (repLeg_cls t e 0)
  refine Exists.elim (hd W r) (fun m hm => ⟨m.cls, fun n => ?_, fun m' hm' => ?_⟩)
  · exact Eq.trans (congrArg GlobularFunctor.cls (hm.left n)) (hr n)
  · -- Uniqueness: correct a representative along the bottom leg, then use rigidity along the
    -- steps.
    obtain ⟨M, hM⟩ := ExtClass.exists_rep m'
    subst hM
    have hJ : ∀ n : Nat, Joined (GlobularFunctor.comp M (d.leg n))
        (GlobularFunctor.comp m (d.leg n)) := fun n => Quotient.exact
      (Eq.trans (hm' n) (Eq.trans (hr n).symm (congrArg GlobularFunctor.cls (hm.left n)).symm))
    have hP : IsRelativeCellular (d.leg 0) := ⟨⟨t, d, rfl, hd⟩⟩
    obtain ⟨M'', hM''0, hMM''⟩ := exists_comp_eq_of_joined hP.obj_injective hP.obj_surjective M
      (GlobularFunctor.comp m (d.leg 0)) (hJ 0)
    have hall := comp_leg_eq_of_joined hE t.chain t.step_surjective d M'' m hM''0
      (fun n => (Joined.comp hMM''.symm (Joined.refl (d.leg (n + 1)))).trans (hJ (n + 1)))
    have hM''m : M'' = m := ChainFrom.CoconeAt.IsColimit.hom_ext hd M'' m hall
    exact Quotient.sound (Eq.subst (motive := fun H => Joined M H) hM''m hMM'')

/-! ### A weak colimit with a bijective bottom leg is a colimit -/

/-- **A weak colimit with a bijective first leg is a colimit** (blueprint
`lem:weak-colimit-strict`). Let `E` be a tabular globular extension (`def:tabular`), `c` a chain
of globular extensions starting at `E` whose steps are surjective on objects, and `d` a cocone
over `c` with vertex `L` whose bottom leg `d_0 : E → L` is injective and surjective on objects. If
the cocone of the classes `[d_n]` is a colimit cocone in the category of globular extensions up
to two-cells (a weak colimit, `def:weak-colimit`), then `d` is a colimit cocone in the category
of globular extensions. The mediating morphism is a representative of the mediating class,
corrected along `d_0` (`lem:correction`); that it mediates, and that it is unique, both come
from rigidity (`lem:rigidity`). -/
theorem isColimit_of_isWeakColimit_cls {E L : GlobularExtension} (hE : IsTabular E)
    (c : ChainFrom extCat E) (hs : ∀ n : Nat, Function.Surjective (c.step n).functor.obj)
    {d : c.CoconeAt L} (hi : Function.Injective (d.leg 0).functor.obj)
    (hsj : Function.Surjective (d.leg 0).functor.obj)
    (hd : IsWeakColimit (ChainFrom.CoconeAt.cls d)) :
    d.IsColimit := by
  intro W μ
  refine Exists.elim (hd W (ChainFrom.CoconeAt.cls μ)) (fun m hm => ?_)
  refine Exists.elim (ExtClass.exists_rep m) (fun M hM => ?_)
  subst hM
  refine Exists.elim (exists_comp_eq_of_joined hi hsj M (μ.leg 0)
    (Quotient.exact (hm.left 0))) (fun M' hM' => ?_)
  have hall : ∀ n : Nat, GlobularFunctor.comp M' (d.leg n) = μ.leg n := by
    intro n
    induction n with
    | zero => exact hM'.left
    | succ n ih =>
      refine eq_of_joined_of_comp_eq (stage_isTabular hE c hs n) (hs n) ?_ ?_
      · exact Eq.trans (congrArg (GlobularFunctor.comp M') (d.leg_step n))
          (Eq.trans ih (μ.leg_step n).symm)
      · exact Quotient.exact (Eq.trans (congrArg (fun f => ExtClass.comp f (d.leg (n + 1)).cls)
          (Quotient.sound hM'.right).symm) (hm.left (n + 1)))
  refine ⟨M', hall, fun M'' hM'' => ?_⟩
  refine eq_of_joined_of_comp_eq hE hsj (Eq.trans (hM'' 0) (hall 0).symm) ?_
  refine Quotient.exact
    (Eq.trans (hm.right M''.cls (fun n => congrArg GlobularFunctor.cls (hM'' n)))
      (hm.right M'.cls (fun n => congrArg GlobularFunctor.cls (hall n))).symm)

/-! ### Relative cellular morphisms are weakly relative cellular -/

/-- **Relative cellular morphisms are weakly relative cellular**, from a presentation (the
proof of blueprint `cor:rel-cellular-weakly` (1)). For a tabular globular extension `E`
(`def:tabular`) and a presentation `P` of a morphism `F : E → E'` as a relative cellular morphism
(`def:rel-cellular`), the class `[F]` is weakly relative cellular (`def:weakly-rel-cellular`). The
chain of classes of the tower of `P`, whose steps adjoin their fillers up to two-cells
(`thm:strict-weak-filling`), has the classes of the legs of `P` as a weak colimit
(`thm:strict-weak-colimit`). -/
theorem RelCellular.isWeaklyRelCellular {E E' : GlobularExtension} (hE : IsTabular E)
    {F : GlobularFunctor E E'} (P : RelCellular F) : F.cls.IsWeaklyRelCellular :=
  ⟨ChainFrom.cls P.tower.chain, ChainFrom.CoconeAt.cls P.cocone,
    fun n => ⟨P.tower.chain.step n, P.tower.fillers n,
      isWeakFillingBy_of_isFillingBy (P.tower.free n), rfl⟩,
    isWeakColimit_cls hE P.tower P.isColimit, congrArg GlobularFunctor.cls P.leg_zero⟩

/-- **Cellular globular extensions are weakly cellular** (blueprint
`cor:rel-cellular-weakly` (2); restated in WeakStrict/Main.lean). Every cellular globular
extension `C` (`def:cellular`) is weakly cellular (`def:weakly-cellular`): a relative cellular
morphism `Θ → C` out of a globular completion has a weakly relative cellular class, since a
completion is tabular (`thm:completion-tabular`). -/
theorem IsCellular.isWeaklyCellular {C : GlobularExtension} (hC : IsCellular C) :
    IsWeaklyCellular C :=
  Exists.elim hC (fun Θ hΘ => Exists.elim hΘ.right (fun F hF => Nonempty.elim hF (fun P =>
    ⟨Θ, F, hΘ.left, P.isWeaklyRelCellular hΘ.left.isTabular⟩)))

/-- **Relative cellular morphisms are weakly relative cellular** (blueprint
`cor:rel-cellular-weakly` (1); restated in WeakStrict/Main.lean). For a tabular globular
extension `E` (`def:tabular`) and a relative cellular morphism `F : E → E'`
(`def:is-rel-cellular`), the class `[F]` is weakly relative cellular
(`def:weakly-rel-cellular`). -/
theorem IsRelativeCellular.isWeaklyRelCellular {E E' : GlobularExtension} (hE : IsTabular E)
    {F : GlobularFunctor E E'} (hF : IsRelativeCellular F) : F.cls.IsWeaklyRelCellular :=
  Nonempty.elim hF (fun P => P.isWeaklyRelCellular hE)

end HomotopyHypothesis.Globular
