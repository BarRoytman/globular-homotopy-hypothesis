import HomotopyHypothesis.Prerequisites.DirectedAmalgam
import HomotopyHypothesis.Prerequisites.PresheafChain

/-!
# Amalgamations in colimits of chains

This file formalizes the chain part of the section "Amalgamations in colimits over a directed set"
(`sec:chain-amalgam`) of the Prerequisites chapter: existence and uniqueness of amalgamations in
the colimit of a chain of presheaves (blueprint `lem:chain-colimit-amalgam-exists`,
`exists_chainColim_amalgam`; `lem:chain-colimit-amalgam-unique`, `chainColim_amalgam_unique`), and
two conditions on the steps under which that colimit sends finite cocone data to limits
(`thm:chain-colimit-sends-to-limits`, `sendsAllToLimits_chainColim_of`).

Let `X_0 → X_1 → ⋯` be a chain of presheaves on a small category `C`, given by its objects
`obj n` and its steps `x_n = step n : X_n → X_{n+1}`, with objectwise colimit `X_∞`
(`Prerequisites/PresheafChain.lean`). Its legs form a colimit cocone under the diagram of the chain
over the directed set ℕ (`chainColim_isColimit_diagram`), and the three statements are the cases of
those of `Prerequisites/DirectedAmalgam.lean` for this cocone in which the later stage is the next
one: the diagram sends `n ≤ n + 1` to `x_{n,n+1} = x_n` (`chainUp_succ`).

The two conditions of the theorem concern the steps rather than the stages, so that they also
cover the tower of the reflection, whose stages need not send the cocone data to limits
(`CoconeData.sendsAllToLimits_reflColim`, `Prerequisites/Reflect.lean`).
-/

set_option autoImplicit false

namespace HomotopyHypothesis.CategoryTheory

section

variable {C : SmallCategory} (obj : Nat → Presheaf C)
  (step : (n : Nat) → PresheafHom (obj n) (obj (n + 1)))

/-- The diagram of the chain sends `n ≤ n + 1` to the step `x_n`, at an element: the elementwise
form of `x_{n,n+1} = x_n` (`lem:chain-composite`; no blueprint node of its own). -/
theorem chainUp_succ_app (n : Nat) (b : C.Obj) (y : (obj n).obj b) :
    (chainUp (C := presheafCat C) obj step (Nat.le_succ n)).app b y = (step n).app b y :=
  congrArg (fun t : PresheafHom (obj n) (obj (n + 1)) => t.app b y)
    (chainUp_succ (C := presheafCat C) obj step n)

/-- **Amalgamations exist in the colimit of a chain** (blueprint
`lem:chain-colimit-amalgam-exists`). Let `G` be a finite graph, `D : Fr(G) → C` a functor, `P` an
object of `C` and `ℓ_v : D(v) → P` a morphism for every vertex `v` of `G`. Suppose that for every
`n` and every compatible family `t` over `D` in `X_n` some `y ∈ X_{n+1}(P)` satisfies
`ℓ_v^* y = x_n(t_v)` for every `v`. Then for every compatible family `s` over `D` in the colimit
`X_∞` some `z ∈ X_∞(P)` satisfies `ℓ_v^* z = s_v` for every `v`. It is
`lem:directed-colimit-amalgam-exists` for the colimit cocone of `chainColim_isColimit_diagram`, with
the stage `n + 1` after `n`. -/
theorem exists_chainColim_amalgam {G : Graph} (hG : G.IsFinite) {D : Functor G.free C}
    {P : C.Obj} (leg : (v : G.Vert) → C.Hom (D.obj v) P)
    (hfill : ∀ (n : Nat) (s : (v : G.Vert) → (obj n).obj (D.obj v)),
      (obj n).IsCompatible D s →
        ∃ x : (obj (n + 1)).obj P,
          ∀ v : G.Vert, (obj (n + 1)).restrict (leg v) x = (step n).app _ (s v))
    (s : (v : G.Vert) → (chainColim obj step).obj (D.obj v))
    (hs : (chainColim obj step).IsCompatible D s) :
    ∃ z : (chainColim obj step).obj P,
      ∀ v : G.Vert, (chainColim obj step).restrict (leg v) z = s v :=
  (chainColim_isColimit_diagram obj step).exists_presheaf_amalgam hG leg
    (fun n t ht => Exists.elim (hfill n t ht) (fun y hy =>
      ⟨n + 1, Nat.le_succ n, y, fun v => Eq.trans (hy v) (chainUp_succ_app obj step n _ _).symm⟩))
    s hs

/-- **Amalgamations in the colimit of a chain are unique** (blueprint
`lem:chain-colimit-amalgam-unique`). Let `V` be a finite set, `P` an object of `C` and
`ℓ_v : b_v → P` a morphism of `C` for every `v ∈ V`. Suppose that for every `n` the step `x_n`
identifies any two elements of `X_n(P)` with equal restrictions along all the `ℓ_v`. Then any two
elements of the colimit `X_∞(P)` with equal restrictions along all the `ℓ_v` are equal. It is
`lem:directed-colimit-amalgam-unique` for the colimit cocone of `chainColim_isColimit_diagram`, with
the stage `n + 1` after `n`. -/
theorem chainColim_amalgam_unique {V : Type} (hV : IsFinite V) {b : V → C.Obj}
    {P : C.Obj} (leg : (v : V) → C.Hom (b v) P)
    (hident : ∀ (n : Nat) (x x' : (obj n).obj P),
      (∀ v : V, (obj n).restrict (leg v) x = (obj n).restrict (leg v) x') →
        (step n).app _ x = (step n).app _ x')
    (z z' : (chainColim obj step).obj P)
    (h : ∀ v : V,
      (chainColim obj step).restrict (leg v) z
        = (chainColim obj step).restrict (leg v) z') : z = z' :=
  (chainColim_isColimit_diagram obj step).presheaf_amalgam_unique hV leg
    (fun n y y' hy => ⟨n + 1, Nat.le_succ n, Eq.trans (chainUp_succ_app obj step n _ y)
      (Eq.trans (hident n y y' hy) (chainUp_succ_app obj step n _ y').symm)⟩) z z' h

/-- **When the colimit of a chain sends cocone data to limits** (blueprint
`thm:chain-colimit-sends-to-limits`). Let `Φ` be finite cocone data in `C`, with cocones `c_i`
under diagrams `D_i`, and let `X_0 → X_1 → ⋯` be a chain of presheaves on `C` whose steps `x_n`
satisfy two conditions at the cocones of `Φ`: (fill) for every `n` and every family `(i, s)` over
`Φ` in `X_n`, some element of `X_{n+1}(|c_i|)` restricts along the legs of `c_i` to `x_n(s)`;
(identify) for every `n` and every index `i`, `x_n` identifies any two elements of `X_n(|c_i|)`
with equal restrictions along the legs of `c_i`. Then the colimit of the chain, computed
objectwise, sends `Φ` to limits. It is `thm:directed-colimit-sends-to-limits` for the colimit
cocone of `chainColim_isColimit_diagram`, with the stage `n + 1` after `n`. -/
theorem sendsAllToLimits_chainColim_of (Φ : CoconeData C) (hΦ : Φ.IsFinite)
    (hfill : ∀ (n : Nat) (p : Φ.Family (obj n)),
      ∃ x : (obj (n + 1)).obj (Φ.cocone p.index).pt,
        ∀ j : (Φ.graph p.index).Vert,
          (obj (n + 1)).restrict ((Φ.cocone p.index).leg j) x = (step n).app _ (p.family j))
    (hident : ∀ (n : Nat) (i : Φ.Index) (x x' : (obj n).obj (Φ.cocone i).pt),
      (∀ j : (Φ.graph i).Vert,
        (obj n).restrict ((Φ.cocone i).leg j) x = (obj n).restrict ((Φ.cocone i).leg j) x') →
        (step n).app _ x = (step n).app _ x') :
    (chainColim obj step).SendsAllToLimits Φ :=
  (chainColim_isColimit_diagram obj step).presheaf_sendsAllToLimits Φ hΦ
    (fun n p => Exists.elim (hfill n p) (fun y hy =>
      ⟨n + 1, Nat.le_succ n, y, fun v => Eq.trans (hy v) (chainUp_succ_app obj step n _ _).symm⟩))
    (fun n i y y' hy => ⟨n + 1, Nat.le_succ n, Eq.trans (chainUp_succ_app obj step n _ y)
      (Eq.trans (hident n i y y' hy) (chainUp_succ_app obj step n _ y').symm)⟩)

end

end HomotopyHypothesis.CategoryTheory
