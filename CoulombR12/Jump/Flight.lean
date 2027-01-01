import CoulombR12.Jump.Splice
import CoulombR3.Section2.RoughShortHardFlow

/-! Realize the independent-side approximation in the same forced integral flow as the tree recursion. Adapted from ATG RoughShortHardFlow. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Jump
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

theorem flight (B : RoughSpatialField)
    {a b s τ t j j' H η K : ℝ} {force : ℝ → R3}
    (hH : 0 ≤ H) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hτ : τ ∈ Icc a b)
    (hside : side j τ H s) (hother : side j' τ H t)
    (hi : IntegrableOn force (Icc a b))
    (hI : ∫ u in Icc a b, ‖force u‖ ≤ K)
    (htail : ∫ u in {u ∈ Icc a b | H ≤ |u - τ|}, ‖force u‖ ≤ K * H)
    (p : PhasePoint) (x u : R3) (hx : ‖x‖ ≤ η) :
    let hn : IntegrableOn (fun t => -force t) (Icc a b) := hi.neg
    let hz : IntegrableOn (0 : ℝ → R3) (Icc a b) := integrableOn_zero
    let entry := (B.flow hs hn).atPhase p τ
    let child := (B.flow hτ hi).atPhase (entry + (x,u)) t
    let smoothEntry := (B.flow hs hz).atPhase p τ
    let kick := u + (∫ r in τ..j, force r) + ∫ r in τ..j', force r
    let out := (B.flow hτ hz).atPhase (smoothEntry.1,smoothEntry.2+kick) t
    let D := b - a
    let G := Real.exp (D * (1 + B.lip))
    ‖entry.1 - smoothEntry.1‖ ≤ (K*H + K*H*(D+2))*G ∧
    ‖child.1 - out.1‖ + ‖child.2 - out.2‖ ≤
      ((K*H + K*H*(D+2))*G + η + K*H*(D+2))*G + K*H := by
  intro hn hz entry child smoothEntry kick out D G
  let P := RoughLeg.ofSpatialFlow B hs hn p
  let Z := RoughLeg.ofSpatialFlow B hτ hi (entry + (x,u))
  let U := RoughLeg.ofSpatialFlow B hs hz p
  let V := RoughLeg.ofSpatialFlow B hτ hz (smoothEntry.1,smoothEntry.2+kick)
  have hinX : U.x s = P.x s := by
    change ((B.flow hs hz).atPhase p s).1 = ((B.flow hs hn).atPhase p s).1
    rw [(B.flow hs hz).initial hs,(B.flow hs hn).initial hs]
  have hinV : U.v s = P.v s := by
    change ((B.flow hs hz).atPhase p s).2 = ((B.flow hs hn).atPhase p s).2
    rw [(B.flow hs hz).initial hs,(B.flow hs hn).initial hs]
  have hxJump : ‖Z.x τ - P.x τ‖ ≤ η := by
    change ‖((B.flow hτ hi).atPhase (entry+(x,u)) τ).1 - entry.1‖ ≤ _
    rw [(B.flow hτ hi).initial hτ]
    change ‖entry.1 + x - entry.1‖ ≤ _
    simpa only [add_sub_cancel_left] using hx
  have hvJump : Z.v τ - P.v τ = u := by
    change ((B.flow hτ hi).atPhase (entry+(x,u)) τ).2 - entry.2 = u
    rw [(B.flow hτ hi).initial hτ]
    exact add_sub_cancel_left _ _
  have hxLaunch : V.x τ = U.x τ := by
    change ((B.flow hτ hz).atPhase _ τ).1 = smoothEntry.1
    rw [(B.flow hτ hz).initial hτ]
  have hvLaunch : V.v τ = U.v τ + kick := by
    change ((B.flow hτ hz).atPhase _ τ).2 = smoothEntry.2 + kick
    rw [(B.flow hτ hz).initial hτ]
  exact splice hH hη B.lip_nonneg hK hs ht hτ hside hother hi hI htail
    (fun t _ => B.value_lipschitz t) P Z U V u hinX hinV hxJump hvJump hxLaunch hvLaunch

end
end CoulombR12.Jump
