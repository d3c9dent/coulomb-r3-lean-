import CoulombR12.PairKernel.Isolation
import CoulombR12.Dates.Intense

/-! Dyadic slack, including the factor two at the upper endpoint of the first high range. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairKernel
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open CoulombR3.Section3.TwoChords
open TwoChords.Residence (Test Shell equivalent base thin thick reserve shellC)
open TreeVolume (actual)
open CoulombR3.Section4.Marginal (Free)
open Restoration (R Rp)
open VelocityTest (name)
open Residence (same_at)
open Fan (absorb)
variable {n : ℕ} {a M D Z σ η χ μ β s t p q K E Y₀ C H N δ u r V W : ℝ}
    {P : GroupSystem n} {i j l : Fin n} {e f g : LocalEdge P}
    {A : Graph.Settings} {F : FlowData a σ} {w : Coordinates.Range}
    {cal : Calibration F.base} {Λ : Finset ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n} {w₀ : Monitor.Targets}
    {X Y : ℝ → PhasePoint} {S : Set (Fin n)} {o : Option (LocalEdge P)}
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open Section2.Sync
variable {B : VlasovBackground}
variable {U : Calibration B}

def gain (U : Calibration B) (K : ℝ) := 2*U.Cq*K

lemma gain_two (U : Calibration B) (k : 1 ≤ K) : 2 ≤ gain U K :=
  le_trans (by norm_num : (2:ℝ) ≤ 2*1*1) (mul_le_mul
    (mul_le_mul_of_nonneg_left U.cq (by norm_num)) k zero_le_one (by positivity [U.cq]))

structure Room (w : Coordinates.Range) (U : Calibration B) (A : Graph.Settings)
    (K μ N : ℝ) : Prop where
  first : 1 ≤ K
  ms : μ ≤ μ₀
  logA : A.A*Real.log N ≤ N^(μ/2)
  logL : (A.A/U.lower)*Real.log N ≤ N^(μ/2)
  logB : (bulkTraceConst B w.β*A.A)*Real.log N ≤ N^(μ/2)
  logH : Dates.cost U A*Real.log N ≤ N^ι₀
  enough : raw B w * base μ N ≤ reserve μ N
  high : 4 ≤ N^(2*ι₀)
  light : 4 ≤ N^(1/6-3*μ/4)
  cover : 4*U.Cq^2 ≤ N^(1/6-3*μ/4)
  room : K*gain U K*base μ N ≤ reserve μ N
  cut : (4*raw B w)^2 * N^(1-3*ι₀) ≤ N^(1-ι₀/2)
  middle : 2*N^(1/2-ι₀) ≤ N^(1/2-ι₀/2-μ₁)
  below : thick μ N ≤ N^(-(1/3:ℝ))

theorem room (w : Coordinates.Range) (U : Calibration B) (A : Graph.Settings)
    (mp : 0 < μ) (ms : μ ≤ μ₀) (k : 1 ≤ K) :
    ∀ᶠ n : ℕ in atTop, Room w U A K μ n := by
  have cp : 0 ≤ Dates.cost U A := by
    unfold Dates.cost Calibration.qf
    positivity [B.hT,U.pos2,U.pos3,U.hp,zero_lt_one.trans_le U.cq,U.cp,A.ap]
  have us : μ ≤ 1/100 := ms.trans (by norm_num [μ₀,Tree.d₀,Fan.η])
  have hp : Tendsto (fun n : ℕ => (n:ℝ)^(1/6-3*μ/4)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1/6-3*μ/4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Residence.ignore_log mp A.ap.le,
    Residence.ignore_log mp (div_pos A.ap U.lp).le,
    Residence.ignore_log mp (mul_pos (bulkTraceConst_pos B w.β) A.ap).le,
    Residence.ignore_log (mul_pos (by norm_num : (0:ℝ) < 2) ip) cp,
    Residence.ample mp (raw B w),((tendsto_rpow_atTop
      (show 0 < 2*ι₀ by linarith [ip])).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 4), hp.eventually (eventually_ge_atTop 4),
    hp.eventually (eventually_ge_atTop (4*U.Cq^2)),Residence.ample mp (K*gain U K),
    Fan.absorb ((4*raw B w)^2) (show 1-3*ι₀ < 1-ι₀/2 by linarith [ip]),
    Fan.absorb 2 (show 1/2-ι₀ < 1/2-ι₀/2-μ₁ by norm_num [ι₀,μ₁,μ₀,Tree.d₀,Fan.η]),
    eventually_ge_atTop 1] with n a b c d e f g h i j l m
  rw [show 2*ι₀/2 = ι₀ by ring] at d
  exact ⟨k,ms,a,b,c,d,e,f,g,h,i,j,l,Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast m : (1:ℝ) ≤ n) (by linarith : -(1/2:ℝ)+3*μ ≤ -(1/3:ℝ))⟩

end
end CoulombR12.PairKernel
