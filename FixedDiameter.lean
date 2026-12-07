import CapturedTuple
import HalfLocal
import Encode
import Finite100000
open private OMA.R_oeis_a048820_R1.branch_value OMA.R_oeis_a048820_R1.crossing_preimage from OMAReductions.R_oeis_a048820_R1

namespace MinkowskiMidpoints.Precision
open OMA.S_oeis_a048820 Set

theorem image_gap {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {s t : ℝ}
    (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1)
    (cs : f s=(4+s)/(12-5*s)) (ct : f t=(4+t)/(12-5*t)) (n : ℕ)
    (single : (rowsR n).length=1) : (2:ℝ)^n*|f s-f t|≤1 := by
  rw [←residual_eq,List.length_map] at single
  have card : (CapturedTuple.live n).length=1 := by
    change (tupleLayer n).length=1
    rwa [←tuple_layer_eq,List.length_map]
  obtain ⟨u,one⟩ := List.length_eq_one_iff.mp card
  obtain ⟨v,memv,sv,vs⟩ := CapturedTuple.cover hf hs cs n
  obtain ⟨w,memw,tw,wt⟩ := CapturedTuple.cover hf ht ct n
  rw [one,List.mem_singleton] at memv memw
  subst v
  subst w
  by_cases le : f t≤f s
  · rw [abs_of_nonneg (sub_nonneg.mpr le),mul_sub];linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge le)),mul_neg,mul_sub];linarith

theorem fixed_gap {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {x y : ℝ}
    (hx : x∈Ioo 0 (1/2:ℝ)) (hy : y∈Ioo 0 (1/2:ℝ)) (fx : f x=x) (fy : f y=y) (n : ℕ)
    (single : (rowsR n).length=1) : (2:ℝ)^(n+5)*|x-y|≤1 := by
  obtain ⟨s,hs,xs,cs⟩ := OMA.R_oeis_a048820_R1.crossing_preimage hf (OMA.half_localization f hf x hx fx) fx
  obtain ⟨t,ht,yt,ct⟩ := OMA.R_oeis_a048820_R1.crossing_preimage hf (OMA.half_localization f hf y hy fy) fy
  have a := OMA.R_oeis_a048820_R1.branch_value hf ⟨hs.1.le,hs.2.le⟩
  have b := OMA.R_oeis_a048820_R1.branch_value hf ⟨ht.1.le,ht.2.le⟩
  rw [←xs,fx] at a
  rw [←yt,fy] at b
  have e : x-y=(f s-f t)/32 := by linarith
  have gap := image_gap hf ⟨hs.1.le,hs.2.le⟩ ⟨ht.1.le,ht.2.le⟩ cs ct n single
  rw [e,abs_div,abs_of_pos (by norm_num : (0:ℝ)<32),pow_add]
  convert gap using 1 <;> ring

theorem one_hundred_thousand {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {x y : ℝ}
    (hx : x∈Ioo 0 (1/2:ℝ)) (hy : y∈Ioo 0 (1/2:ℝ)) (fx : f x=x) (fy : f y=y) :
    (2:ℝ)^100005*|x-y|≤1 :=
  fixed_gap hf hx hy fx fy 100000 (FiniteCheck.all100000 _ (by decide) (by decide))
end MinkowskiMidpoints.Precision
