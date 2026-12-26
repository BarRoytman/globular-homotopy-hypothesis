import HomotopyHypothesis.Transfinite.ExtRounds

/-!
# The rounds of a presentation of a morphism of globular extensions: the next round, the rounds

Let `I` be a well-ordered set, `F : C → D` a morphism of globular extensions and `P` a
presentation of length `I` of `F` as a relative cellular morphism, with the notation of
`Transfinite/ExtRounds.lean`: a round `S` has globular extensions `B^u`, transitions `t^{u,u'}`,
morphisms `π^u : B^u → E_u` to the levels and the set `Adj(S)` of the generators adjoined before
it; its step at a level `u` is `b^u : B^u → B^u_+`, adjoining exactly fillers `φ^u_g` of the
pairs `t^{src(g),u}(q_g)`, `g ∈ N_u(S)`; and the next round has the transitions `t^{u,u'}_+` and
the morphisms `π^u_+`.

This file proves the laws of the next round, defines the next round and the rounds `S_n`, and
proves when a generator is new at a round. It formalizes, in the blueprint section "The rounds"
(`sec:transfinite-rounds`), the lemma `lem:rounds-ext-next-laws` (`Round.nextT_refl`,
`Round.nextT_comp`, `Round.nextPi_nat`), the definition `def:rounds-ext-next` (`Round.next`,
`rounds`), and the lemmas `lem:rounds-ext-new-unique` (`done_of_new`, `new_unique`) and
`lem:rounds-ext-new-exists` (`exists_new_of_done`, `exists_new_of_pair`).

Each law of the next round is an equation between two morphisms out of `B^u_+` that extend the
same morphism along `b^u` and carry every `φ^u_g` to the same filler; the uniqueness clause of
the filling property of `b^u` (`def:is-filling-by`) gives the equation. The conditions on fillers
are checked as equations of packaged cells (`extends_iff_cellT`, `rem:extends-packaged`).

The rounds are defined by recursion on `n ∈ ℕ` alone, every round at all the levels at once:
`S_0` is round `0` and `S_{n+1}` is the next round of `S_n`, by definition (`rounds_succ`). That
every generator is new at some round needs the colimit property of the rounds at the stages; it
is `exists_new`, in `Transfinite/ExtStage.lean`.

## Background

Recall from `Cellular/FillingIso.lean` that `extends_iff_cellT` states the extension condition
(`def:extends`) as an equation of morphisms and equations of packaged cells
(`rem:extends-packaged`), and that `extends_of_eq K U h` says that a morphism `U` with
`U ∘ G = G'` extends `G'` along `G`, carrying the fillers of `K` to their images under `U`, read
as fillers of the images under `G'` along `h`. Recall from `Globular/CellTriple.lean`
(`rem:packaged-cells`) that the packaged cell of the image of a cell under a composite is that of
the iterated image (`GlobularFunctor.cellT_comp`), that a morphism carries equal packaged cells to
equal packaged cells (`GlobularFunctor.cellT_congr`), and that equal morphisms carry a cell to
equal packaged cells (`GlobularFunctor.cellT_eq_of_eq`); and from `Globular/Cell.lean` that the
identity morphism carries every cell to itself (`GlobularFunctor.id_cell`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.Globular

open CategoryTheory

section Rounds

variable {C D : GlobularExtension} {F : GlobularFunctor C D} {I : Type} {W : WellOrder I}
  {P : TRelCellular W F}

/-- The transition of the next round from a level to itself is the identity
(`lem:rounds-ext-next-laws`, part (1)): for a round `S` and a level `u`, `t^{u,u}_+ = id`. Since
`t^{u,u} = id`, both `t^{u,u}_+` and the identity of `B^u_+` extend `b^u` along `b^u`, carrying
each `φ^u_g` to itself. -/
theorem Round.nextT_refl (S : Round P) (u : Level I) (h : Level.le W u u) :
    S.nextT h = GlobularFunctor.id (S.nextB u) := by
  have hid : Extends (S.K u) (S.kT h) (GlobularFunctor.id (S.nextB u)) := by
    refine (extends_iff_cellT _ _ _).mpr ⟨?_, fun g => ?_⟩
    · have ht : GlobularFunctor.comp (S.ι u) (S.t h)
          = GlobularFunctor.comp (S.ι u) (GlobularFunctor.id (S.B u)) :=
        congrArg (fun T => GlobularFunctor.comp (S.ι u) T) (S.t_refl u h)
      exact ht.symm
    · have hc : (S.nextB u).cellT ((GlobularFunctor.id (S.nextB u)).cell (S.φ u g).cell)
          = (S.nextB u).cellT (S.φ u g).cell :=
        congrArg (fun c => (S.nextB u).cellT c)
          (GlobularFunctor.id_cell (S.nextB u) (S.φ u g).cell)
      exact Eq.trans hc (S.kT_cellT h g).symm
  exact ((S.isFill u) (S.nextB u) _ (S.kT h)).right _ _ (S.nextT_extends h) hid

/-- The transitions of the next round compose (`lem:rounds-ext-next-laws`, part (2)): for a round
`S` and levels `u ≤ u' ≤ u''`, `t^{u',u''}_+ ∘ t^{u,u'}_+ = t^{u,u''}_+`. Both sides extend
`b^{u''} ∘ t^{u,u''}` along `b^u`, by `t^{u,u'}_+ ∘ b^u = b^{u'} ∘ t^{u,u'}` at both steps and
`t^{u',u''} ∘ t^{u,u'} = t^{u,u''}`; and both carry `φ^u_g` to `φ^{u''}_g`, the left side through
`φ^{u'}_g`. -/
theorem Round.nextT_comp (S : Round P) {u u' u'' : Level I} (h₁ : Level.le W u u')
    (h₂ : Level.le W u' u'') (h₃ : Level.le W u u'') :
    GlobularFunctor.comp (S.nextT h₂) (S.nextT h₁) = S.nextT h₃ := by
  have hcomp : Extends (S.K u) (S.kT h₃) (GlobularFunctor.comp (S.nextT h₂) (S.nextT h₁)) := by
    refine (extends_iff_cellT _ _ _).mpr ⟨?_, fun g => ?_⟩
    · show GlobularFunctor.comp (S.nextT h₂) (GlobularFunctor.comp (S.nextT h₁) (S.ι u)) = _
      refine Eq.trans (congrArg (fun T => GlobularFunctor.comp (S.nextT h₂) T)
        (S.nextT_ι h₁)) ?_
      refine Eq.trans (congrArg (fun T => GlobularFunctor.comp T (S.t h₁)) (S.nextT_ι h₂)) ?_
      exact congrArg (fun T => GlobularFunctor.comp (S.ι u'') T) (S.t_comp h₁ h₂ h₃)
    · refine Eq.trans (GlobularFunctor.cellT_comp (S.nextT h₂) (S.nextT h₁) (S.φ u g).cell) ?_
      refine Eq.trans ((S.nextT h₂).cellT_congr (S.nextT_φ h₁ g)) ?_
      refine Eq.trans (S.nextT_φ h₂ (S.raise h₁ g)) ?_
      exact (S.kT_cellT h₃ g).symm
  exact ((S.isFill u) (S.nextB u'') _ (S.kT h₃)).right _ _ hcomp (S.nextT_extends h₃)

/-- The morphisms of the next round to the levels are compatible with the transitions
(`lem:rounds-ext-next-laws`, part (3)): for a round `S` and levels `u ≤ u'`,
`π^{u'}_+ ∘ t^{u,u'}_+ = F_{u,u'} ∘ π^u_+`. Both sides extend `F_{u,u'} ∘ π^u` along `b^u` and
carry `φ^u_g` to `F_{u,u'}(π^u_+(φ^u_g))`: the right side by `extends_of_eq`; the left side by
`π^{u'}_+ ∘ b^{u'} = π^{u'}`, `t^{u,u'}_+ ∘ b^u = b^{u'} ∘ t^{u,u'}` and the condition
`π^{u'} ∘ t^{u,u'} = F_{u,u'} ∘ π^u` of the round, and on the fillers by the equations of packaged
cells
`π^{u'}_+(t^{u,u'}_+(φ^u_g)) = π^{u'}_+(φ^{u'}_g) = F_{st(g),u'}(h_g) = F_{u,u'}(F_{st(g),u}(h_g))
= F_{u,u'}(π^u_+(φ^u_g))`, the third by `lem:levels-chain-ext`. -/
theorem Round.nextPi_nat (S : Round P) {u u' : Level I} (h : Level.le W u u') :
    GlobularFunctor.comp (S.nextPi u') (S.nextT h)
      = GlobularFunctor.comp (levMap P h) (S.nextPi u) := by
  have hU : GlobularFunctor.comp (GlobularFunctor.comp (levMap P h) (S.nextPi u)) (S.ι u)
      = GlobularFunctor.comp (levMap P h) (S.π u) :=
    congrArg (fun T => GlobularFunctor.comp (levMap P h) T) (S.nextPi_ι u)
  have hR : Extends (S.K u) _ (GlobularFunctor.comp (levMap P h) (S.nextPi u)) :=
    extends_of_eq (S.K u) _ hU
  refine ((S.isFill u) (levObj P u') _ _).right _ _ ?_ hR
  refine (extends_iff_cellT _ _ _).mpr ⟨?_, fun g => ?_⟩
  · show GlobularFunctor.comp (S.nextPi u') (GlobularFunctor.comp (S.nextT h) (S.ι u)) = _
    refine Eq.trans (congrArg (fun T => GlobularFunctor.comp (S.nextPi u') T) (S.nextT_ι h)) ?_
    refine Eq.trans (congrArg (fun T => GlobularFunctor.comp T (S.t h)) (S.nextPi_ι u')) ?_
    exact S.π_nat h
  · refine Eq.trans (GlobularFunctor.cellT_comp (S.nextPi u') (S.nextT h) (S.φ u g).cell) ?_
    refine Eq.trans ((S.nextPi u').cellT_congr (S.nextT_φ h g)) ?_
    refine Eq.trans (S.nextPi_φ u' (S.raise h g)) ?_
    refine Eq.trans ?_ (Filler.cast_cellT hU _).symm
    show _ = (levObj P u').cellT
      ((GlobularFunctor.comp (levMap P h) (S.nextPi u)).cell (S.φ u g).cell)
    refine Eq.trans ?_ (GlobularFunctor.cellT_comp (levMap P h) (S.nextPi u) (S.φ u g).cell).symm
    refine Eq.trans ?_ ((levMap P h).cellT_congr (S.nextPi_φ u g)).symm
    refine Eq.trans ?_ (GlobularFunctor.cellT_comp (levMap P h) (levMap P g.property.2)
      (P.tower.filler g.val.1 g.val.2).cell)
    have hlev : GlobularFunctor.comp (levMap P h) (levMap P g.property.2)
        = levMap P (S.raise h g).property.2 :=
      levMap_comp P g.property.2 h (S.raise h g).property.2
    exact (GlobularFunctor.cellT_eq_of_eq hlev (P.tower.filler g.val.1 g.val.2).cell).symm

/-- The next round (`def:rounds-ext-next`, part (1)). For a round `S`, the round `S^+` with the
globular extensions `B^u_+`, the transitions `t^{u,u'}_+` and the morphisms `π^u_+`, with
`Adj(S^+) = Adj(S) ∪ {g | g is new at S}`. Its conditions are `Round.nextT_refl`,
`Round.nextT_comp` and `Round.nextPi_nat`. -/
noncomputable def Round.next (S : Round P) : Round P where
  B := S.nextB
  t := S.nextT
  t_refl := S.nextT_refl
  t_comp := S.nextT_comp
  π := S.nextPi
  π_nat := S.nextPi_nat
  Done g := S.Done g ∨ S.New g

/-- The rounds of a presentation (`def:rounds-ext-next`, part (2)). For a presentation `P` of length
`I` of `F : C → D` and a natural number `n`, the round `S_n`: round `0` (`Round.zero`) for
`n = 0`, and `S_{n+1} = S_n^+`. The recursion is on `n` alone. -/
noncomputable def rounds (P : TRelCellular W F) (n : Nat) : Round P :=
  Nat.rec (motive := fun _ => Round P) (Round.zero P) (fun _ S => S.next) n

/-- The round `S_{n+1}` is the next round of `S_n`, by definition (`def:rounds-ext-next`, part (2)).
It has no blueprint node of its own. -/
theorem rounds_succ (P : TRelCellular W F) (n : Nat) :
    rounds P (n + 1) = (rounds P n).next := rfl

/-- A generator new at a round is adjoined before every later round (`lem:rounds-ext-new-unique`,
part (1)): if a generator `g` of `P` is new at `S_n`, then `g ∈ Adj(S_m)` for every `m > n`. By
induction on `m`. -/
theorem done_of_new (P : TRelCellular W F) {g : P.tower.Gen} {n : Nat}
    (h : (rounds P n).New g) : ∀ m : Nat, n < m → (rounds P m).Done g := by
  intro m
  induction m with
  | zero => exact fun hlt => absurd hlt (Nat.not_lt_zero n)
  | succ m ih =>
    intro hlt
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with
    | inl he =>
      subst he
      exact Or.inr h
    | inr hl => exact Or.inl (ih hl)

/-- A generator is new at one round at most (`lem:rounds-ext-new-unique`, part (2)): if a generator
`g` of `P` is new at `S_n` and at `S_m`, then `n = m`. -/
theorem new_unique (P : TRelCellular W F) {g : P.tower.Gen} {n m : Nat}
    (hn : (rounds P n).New g) (hm : (rounds P m).New g) : n = m := by
  cases Nat.lt_trichotomy n m with
  | inl hlt => exact absurd (done_of_new P hn m hlt) hm.left
  | inr h =>
    cases h with
    | inl he => exact he
    | inr hlt => exact absurd (done_of_new P hm n hlt) hn.left

/-- A generator adjoined before a round was new at some round (`lem:rounds-ext-new-exists`, part
(1)): if a generator `g` of `P` lies in `Adj(S_n)` for some `n`, then `g` is new at `S_m` for some
`m`. By induction on `n`. -/
theorem exists_new_of_done (P : TRelCellular W F) {g : P.tower.Gen} :
    ∀ n : Nat, (rounds P n).Done g → ∃ m : Nat, (rounds P m).New g := by
  intro n
  induction n with
  | zero => exact fun h => False.elim h
  | succ n ih =>
    intro h
    cases h with
    | inl hd => exact ih hd
    | inr hn => exact ⟨n, hn⟩

/-- A generator whose pair comes from a round at its source stage is new at some round
(`lem:rounds-ext-new-exists`, part (2)): for a generator `g` of `P`, a natural number `n` and a
parallel pair `q` of `B^{src(g)}_n` with `π^{src(g)}_n(q) = p_g`, the generator `g` is new at
`S_m` for some `m`: at `S_n` if `g ∉ Adj(S_n)`, and by part (1) otherwise. -/
theorem exists_new_of_pair (P : TRelCellular W F) {g : P.tower.Gen} {n : Nat}
    (q : ParallelPair ((rounds P n).B (.stage (P.tower.src g.1 g.2))))
    (hq : ParallelPair.map ((rounds P n).π (.stage (P.tower.src g.1 g.2))) q
      = P.tower.pair g.1 g.2) : ∃ m : Nat, (rounds P m).New g :=
  Classical.byCases (fun hd : (rounds P n).Done g => exists_new_of_done P n hd)
    (fun hd => ⟨n, hd, q, hq⟩)

end Rounds

end HomotopyHypothesis.Globular
