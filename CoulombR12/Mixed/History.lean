import CoulombR12.Mixed.Cross
import CoulombR12.Mixed.Both

/-! Effective secondary height for Lebesgue integration only.
The stopping test itself always retains the actual secondary maximum. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Mixed
open CoulombR3.Section2.Repeat
variable {N K c s u v p Q τ a b L C I I' : ℝ} {r q : ℝ → ℝ} {J : Set ℝ}
variable {z b₀ H D A B d ℓ x y : ℝ}

def remote (s ℓ D : ℝ) : ℝ := if ℓ < s then D else 0

theorem remote_le (l : 0 ≤ D) : 0 ≤ remote s ℓ D ∧ remote s ℓ D ≤ D := by
  unfold remote
  split <;> simp [l]

structure History (N s c C : ℝ) (r : ℝ → ℝ) extends Scene N s c C r where
  H : ℝ
  D : ℝ
  small : s ≤ 1
  hn : 0 < H
  dn : 0 ≤ D
  total : ∀ {J}, MeasurableSet J → J ⊆ Icc 0 s → Control N Q C H r J
  away : ∀ {J}, MeasurableSet J → J ⊆ Icc 0 s → J ⊆ {t : ℝ | |t-τ| ≤ lag}ᶜ → Control N Q C D r J

def history {k : ℕ} {P : GroupSystem k} {i j : Fin k} (F : Profile P i j)
    (cap : pulseTheta P.N F.p F.Q ≤ C) (k2 : F.K₂ ≤ C) (k3 : F.K₃ ≤ C)
    (hs : P.t₁ ≤ 1) : History P.N P.t₁ F.c C (P.r i j) where
  toScene := scene F cap k2
  H := F.Dscale
  D := remote P.t₁ F.lag F.ss
  small := hs
  hn := F.Dscale_pos
  dn := (remote_le F.hss).1
  total := fun m l => control_of_cap F.law k2 k3 F.Dscale_pos.le m l
    (fun _ ht => F.law.maximum (l ht))
  away := by
    intro J m l w
    refine control_of_cap F.law k2 k3 (remote_le F.hss).1 m l ?_
    intro t ht
    have e : F.lag < |t-F.tau| := lt_of_not_ge (w ht)
    have b : |t-F.tau| ≤ P.t₁ := by
      rw [abs_le]
      constructor <;> linarith [(l ht).1,(l ht).2,F.htau.1,F.htau.2]
    rw [remote,ite_eq_left (e.trans_le b)]
    exact F.law.away (l ht) e.le

namespace History
variable (F : History N s c C r) (G : History N u c C q)

theorem clock (l : J ⊆ Icc 0 s) (t : ℝ) (ht : t ∈ J) : |t-F.τ| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [(l ht).1,(l ht).2,F.time.1,F.time.2,F.small]

theorem disjoint (lag : F.lag = G.lag) (gap : 2*F.lag < |F.τ-G.τ|) :
    F.window ⊆ G.windowᶜ := by
  intro t ht h
  have a : |t-F.τ| ≤ F.lag := ht
  have b : |t-G.τ| ≤ G.lag := h
  rw [abs_sub_comm] at a
  linarith [abs_sub_le F.τ t G.τ]

theorem joint (lag : F.lag = G.lag) (gap : |F.τ-G.τ| ≤ 2*F.lag) :
    ∀ t ∈ F.window ∪ G.window, |t-F.τ| ≤ 4*F.lag := by
  rintro t (h|h)
  · linarith [show |t-F.τ| ≤ F.lag from h,F.gap]
  · rw [abs_sub_comm] at gap
    linarith [show |t-G.τ| ≤ G.lag from h,abs_sub_le t G.τ F.τ,F.gap]

end History
end Passages.Mixed
end
end CoulombR12
