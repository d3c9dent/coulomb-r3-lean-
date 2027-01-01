import CoulombR12.PinDensity.Cost

/-! Sharp separate price on a tree, after paying the marked inverse. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PinDensity
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Background
open TreeVolume (out start pre free scale rate)
open Passages Passages.Angles
variable {a T N Q p R C M u r s η c A : ℝ}
    {w : Coordinates.Range} {B : VlasovBackground} {cal : Calibration B}
    {n : ℕ} {x : RoughPin}

open Returns (Threshold returnCondition Weights Buffered)
open MarkPins (enlarged)
open Marks (wide)
variable {W : Weights} {F : FlowData a T} {S : Threshold W (Initial.law F.extended)}
    {G : Graph.Settings} {q₁ τ ξ ρ δ h : ℝ} {J₁ : Set PhasePoint}
open Coordinates.Range (Branch)
open TreeVolume (Ed infR spanR boundsR)
open Volume (tagged paired laws)
variable {H : Full n} {q : Branch H} {L : Volume.Shell q} {j : Ed q} {v : ℝ}
    {J : Set (Sym2 (Fin n))}
    {Y : Set (PhasePoint × RoughPin)} {b : ℝ≥0∞}

def scaleP (N q h : ℝ) := radius N q / Real.sqrt h

lemma scale_pos (np : 0 < N) (qp : 0 < q₁) (hp : 0 < h) : 0 < scaleP N q₁ h :=
  div_pos (Marks.radius_pos np qp) (Real.sqrt_pos.mpr hp)

structure Reading (F : FlowData a T) (cal : Calibration F.base) (G : Graph.Settings)
    (C M τ ξ ρ : ℝ) (J₁ : Set PhasePoint) (N q₁ h : ℝ) (y : PhasePoint × RoughPin) : Prop where
  top : q₁ ≤ 1
  floor : N^(-(1/3:ℝ)) ≤ 2*q₁
  height : N^ξ ≤ 2*h
  min : scaleP N q₁ h / 2 ≤ ‖(pre y.2).2.1‖
  speed : q₁/cal.Cq ≤ scale N (pre y.2).2
  cost : transport F J₁ G.Tbar C M N (scaleP N q₁ h) q₁ ρ τ y

theorem marked (nn : 3 ≤ (n:ℝ)) (rp : 0 ≤ ρ) (ru : ρ ≤ 1/12)
    {cal : Calibration F.base}
    (cap : Capacity F J₁ G.Tbar C M τ n) (l : Light w cal G τ n)
    (f : j.val ∈ q.order.forest.edgeSet) (out : ¬paired q j)
    (tag : tagged J q j)
    (read : ∀ y ∈ Y, Reading F cal G C M τ ξ ρ J₁ n (L.speed j) (L.height j) y) :
    FullMark.inverse F.base G n (L.speed j) * (volume.prod (laws w cal G v L J j)) Y ≤
      ENNReal.ofReal ((n:ℝ)^(-1+2*ρ+6*τ-ξ)) := by
  rcases Y.eq_empty_or_nonempty with e|⟨x,i⟩
  · rw [e,measure_empty,mul_zero];exact bot_le
  have np : 0 < (n:ℝ) := by linarith
  have e := read _ i
  have pp := scale_pos np (L.pos j) (L.hp j)
  have d := ordinary (v:=v) (L:=L) (J:=J) (G:=G) (Y:=Y) w cal nn l.1 pp (L.pos j)
    (zero_lt_one.trans_le cal.cq) f out (fun y m => ⟨(read y m).min,(read y m).speed⟩)
  have r := motion (Y:=Y) cap (by linarith) (L.pos j) e.top e.floor pp rp ru
    (fun y m => (read y m).cost)
  rw [ite_eq_left tag] at d
  apply le_trans _ (discount (ρ:=ρ) nn (L.pos j) (L.hp j) l e.height)
  apply mul_le_mul_right
  refine (d.trans (mul_le_mul_right r _)).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_right (mul_le_mul_right (density_price np (L.pos j) pp l) _) _

end
end CoulombR12.PinDensity
