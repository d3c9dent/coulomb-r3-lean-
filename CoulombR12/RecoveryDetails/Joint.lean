import CoulombR12.RestorationDetails.Comparison
import CoulombR12.Restore.Theorem

/-! For two actual records the primitive bound and the maximum phase error hold simultaneously, before and after absorption. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.RecoveryDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 CoulombR3.Section2 Restore
open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

open Restoration (R Rp row in_row self_out count_row Live activeTime Pinned Held Stays
  by_moment by_mass mild unitCost drag chord_cost err kick single dy dw distE)
variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restoration (dx kick_cont kick_le small_norm)
open PinMoment (pathIntegral)
variable {V : Set H.verts} {L : ℝ}

open Restoration (width width_nn Bridges count_trail linkAt no_repeat deleted_bill Close segment backwards
  edge_eq dv err_c phase_nn apart)
variable {X M₀ u₀ : ℝ} {J₀ : SimpleGraph H.verts}

open PinMoment (hν)
variable {E G H₀ R₁ : ℝ}

open Restoration (fraction)
variable {P₀ C₀ : ℝ}

open Restoration (ReadSame read_root pin_from_rows)
open RestorationDetails (multiplier)

def Joint (w : Coordinates.Range) (B : VlasovBackground) (D Z v C : ℝ)
    (k b r : ℕ) (H : Full n) (P Q : GroupSystem n) :=
  let N := (n:ℝ)
  let p₀ := N^(-(1/2:ℝ))*N^(3*v)
  let E := multiplier w B Z k b
  ∃ Y U : ℝ, Held P Q H Y ∧
    (∃ y : H.verts, ∃ t ∈ common P Q, err P Q y t = Y) ∧
    0 ≤ U ∧ (∀ z : H.verts, residual B P Q z.val U) ∧
    U ≤ N^(20*((Pruning.cells B:ℝ)+1)*Scales.levels w (r+1)) *
      (N^(-(1/2:ℝ))*N^v + N^(-last w r)*Y) ∧
    Y ≤ E*(2*(100*D*Real.log N+1)*U + (2*w.g:ℕ)*(4*C)*p₀) ∧
    Y ≤ (1+2*E*((2*w.g:ℕ)*(4*C)))*p₀

variable {p : Scales.Tiny w ε}
    (v₀ : Uniform p F cal₀ A Λ M K d D Z η k n)
    (h : Response.Sample F w cal₀ A Λ β d M ε D Z H hn hc)
    (h' : Response.Sample F w cal₀ A Λ β d M ε D Z H hn hc')
    (f : Response.Record w F.base A M K d Z k b r hn hc q t ρ U Y₀ o)
    (g : Response.Record w F.base A M K d Z k b r hn hc' q t ρ U Y₀ o)

include v₀ h h' f g

theorem simultaneous (hm : 1 ≤ M) (sm : Small w cal₀ M D Z k b n)
    (lo : η ≤ v) (cc : 0 ≤ C) (sub : J₀ ≤ H.coe) (con : J₀.Connected)
    (root : q.z x = x) (read : ReadSame (q.scene r t ρ U Y₀) x P Q)
    (close : Close P Q J₀ (q.scene r t ρ U Y₀) (C*boxScaleP0 n v)) :
    Joint w F.base D Z v C k b r H P Q := by
  let c := q.scene r t ρ U Y₀
  let T := h.twin h'
  let a := assemble v₀ h h' f g univ
  let X := boxScaleP0 n v
  have xp : 0 < X := boxScaleP0_pos T.l.positive
  have fixed := pin_from_rows read a.legal
  have crossing : Bridges P Q c J₀ ((4*C)*X) := by
    rw [mul_assoc]
    exact uncast (fun _ _ m => visible v₀.reg.bar h f _ (sub m)) close
  have zero : err P Q x (c.L.anchor x) ≤ 0*X := by
    rw [zero_mul]
    exact (read_root read (a.legal.tree.root_iff.mpr root)).le
  have s : c.L.anchor x ∈ common P Q := by
    refine ⟨le_max_right ..,max_le ?_ T.ha⟩
    rw [a.legal.tree.root_time (a.legal.tree.root_iff.mpr root)]
    exact le_min (f.anchors h.data x root).2 (g.anchors h'.data x root).2
  have rt : Route H univ x J₀ := ⟨trivial,sub,fun _ _ _ => trivial,fun y _ => con x y⟩
  have side := whole T F.base A η fixed
  have scale := fit_box a.hn1.le a.large lo r
  obtain ⟨Y,W,held,⟨y,_,u,hu,hit⟩,res,price,path,envelope⟩ :=
    RestorationDetails.comparison a p v₀.data.scale hm sm side rt xp.le scale
      (by positivity : 0 ≤ 4*C) crossing s zero
  have upper : (n:ℝ)^η ≤ (n:ℝ)^v := Real.rpow_le_rpow_of_exponent_le a.hn1.le lo
  have rad : (n:ℝ)^(-(1/2:ℝ))*(n:ℝ)^(3*v) = X := rfl
  dsimp only [Joint]
  rw [rad]
  refine ⟨Y,W,fun i => held i trivial,⟨y,u,hu,hit⟩,(norm_nonneg _).trans
    (res y trivial u hu u hu),fun i => res i trivial,?_,?_,?_⟩
  · rw [add_zero] at price
    exact price.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left upper (by positivity)) le_rfl) (by positivity))
  · rw [add_zero] at path
    exact path
  · rw [add_zero] at envelope
    exact envelope

end
end CoulombR12.RecoveryDetails
