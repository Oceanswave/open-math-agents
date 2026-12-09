import FixedFreeRowCompleteness
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth

theorem nonfixed_empty_cell {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (X:x∈Ioo (0:ℝ) 1) (nf:f x≠x):
    ∃m j:ℕ,0<j ∧ j<2^m ∧ (j:ℝ)/2^m≤x ∧ x<((j:ℝ)+1)/2^m ∧ fineOverlap m j=∅:=by
  let g:=fun t:ℝ=>|f t-t|
  have gp:0<g x:=abs_pos.mpr (sub_ne_zero.mpr nf)
  have dom:x∈Icc (0:ℝ) 1:=⟨X.1.le,X.2.le⟩
  have cont:ContinuousOn g (Icc 0 1):=(hf.1.sub continuousOn_id).abs
  obtain ⟨δ,δp,near⟩:=Metric.continuousWithinAt_iff.mp (cont x dom) (g x/2) (by positivity)
  have P:0< min δ (min x (g x/2)):=lt_min δp (lt_min X.1 (by positivity))
  obtain ⟨m,H⟩:=exists_pow_lt_of_lt_one P (by norm_num : (1/2:ℝ)<1)
  let M:ℝ:=2^m
  have mp:0<M:=by dsimp [M];positivity
  have e:1/M< min δ (min x (g x/2)):=by simpa [M,div_pow] using H
  have hδ:1/M<δ:=lt_of_lt_of_le e (min_le_left ..)
  have hx:1/M<x:=lt_of_lt_of_le e ((min_le_right ..).trans (min_le_left ..))
  have hg:1/M<g x/2:=lt_of_lt_of_le e ((min_le_right ..).trans (min_le_right ..))
  let j:=⌊x*M⌋₊
  have jp:0<j:=Nat.floor_pos.mpr ((div_lt_iff₀ mp).mp hx).le
  have jm:j<2^m:=by
    apply (Nat.floor_lt (mul_nonneg X.1.le mp.le)).mpr
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using mul_lt_of_lt_one_left mp X.2
  have lo:(j:ℝ)/M≤x:=(div_le_iff₀ mp).mpr (Nat.floor_le (mul_nonneg X.1.le mp.le))
  have hi:x<((j:ℝ)+1)/M:=(lt_div_iff₀ mp).mpr (Nat.lt_floor_add_one _)
  refine ⟨m,j,jp,jm,lo,hi,Set.not_nonempty_iff_eq_empty.mp ?_⟩
  rintro ⟨t,hit⟩
  have dy:=hit.1
  change (j:ℝ)/M≤t ∧ t≤((j:ℝ)+1)/M at dy
  have tunit:t∈Icc (0:ℝ) 1:=⟨(by positivity : 0≤(j:ℝ)/M).trans dy.1,
    dy.2.trans ((div_le_one mp).mpr (by exact_mod_cast jm : (j:ℝ)+1≤(2:ℝ)^m))⟩
  have ft:=((graph_cell hf jm tunit).mp hit).2
  change (j:ℝ)/M≤f t ∧ f t≤((j:ℝ)+1)/M at ft
  rw [add_div] at dy ft hi
  have td:dist t x<δ:=by rw [Real.dist_eq,abs_lt];constructor <;> linarith only [dy.1,dy.2,lo,hi,hδ]
  have G:=near tunit td
  rw [Real.dist_eq,abs_lt] at G
  have bound:g t≤1/M:=abs_le.mpr ⟨by linarith only [dy.2,ft.1],by linarith only [ft.2,dy.1]⟩
  linarith only [bound,G.1,hg]

def rayGap (m i:ℕ):Set ℝ:=
  let z:ℝ:=(i+1:ℕ)/2^m;let s:=rayStops m i
  Ioo (z-1/2^(m+s.1)) (z+1/2^(m+s.2))

theorem open_ray_cover {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (X:x∈Ioo (0:ℝ) 1):
    f x≠x ↔ ∃m i:ℕ,i+1<2^m ∧ rayDet m (i+1)≠0 ∧ x∈rayGap m i:=by
  constructor
  · intro nf
    obtain ⟨m,j,jp,jm,lo,hi,empty⟩:=nonfixed_empty_cell hf X nf
    obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero jp.ne'
    have nz:rayDet m (i+1)≠0:=by
      intro eq
      have den:0<((vertex m (i+1)).2:ℝ):=by exact_mod_cast positive m (i+1)
      have powp:0<(2:ℝ)^m:=by positivity
      have align:point m (i+1)=((i+1:ℕ):ℝ)/2^m:=by
        unfold point
        apply (div_eq_div_iff den.ne' powp.ne').mpr
        have E:((2:ℤ)^m)*(vertex m (i+1)).1=((i+1:ℕ):ℤ)*(vertex m (i+1)).2:=sub_eq_zero.mp eq
        rw [mul_comm ((2:ℤ)^m)] at E
        exact_mod_cast E
      have mono:=MixedGrowth.Chords.point_order (show i+1≤ i+1+1 by omega) (by omega : i+1+1≤2^m)
      have hit:point m (i+1)∈fineOverlap m (i+1):=⟨⟨align.ge,by rw [align];gcongr;linarith⟩,le_rfl,mono⟩
      simpa [empty] using hit
    have miss:¬(fineOverlap (m+0) (2^0*(i+1))).Nonempty:=by simp [empty]
    have stop:(rayStops m i).2=0:=by
      have N:=((first_empty_rays jm nz 0).2.not).mp miss
      omega
    refine ⟨m,i,jm,nz,?_,?_⟩
    · change ((i+1:ℕ):ℝ)/2^m-1/2^(m+(rayStops m i).1)<x
      exact (sub_lt_self _ (by positivity)).trans_le lo
    · change x<((i+1:ℕ):ℝ)/2^m+1/2^(m+(rayStops m i).2)
      simpa only [stop,Nat.add_zero,←add_div] using hi
  · rintro ⟨m,i,fit,nz,mem⟩
    exact dyadic_gap hf fit nz x ⟨mem.1.le,mem.2.le⟩
#print axioms nonfixed_empty_cell
#print axioms open_ray_cover
end MinkowskiSeparation.LevelTest

