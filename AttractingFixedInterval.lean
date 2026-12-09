import UnitSlopePerfectSet
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MixedGrowth.Chords Bisection OMA.S_oeis_a048820 Set Filter
open scoped Topology

theorem orbit_to_only_fixed {f:ℝ→ℝ} {a b x t:ℝ} (init:t∈Icc a b)
    (maps:MapsTo f (Icc a b) (Icc a b)) (cont:ContinuousOn f (Icc a b))
    (order:MonotoneOn f (Icc a b)) (only:∀y∈Icc a b,f y=y → y=x):
    Tendsto (fun n:ℕ=>(f^[n]) t) atTop (𝓝 x):=by
  let u:=fun n:ℕ=>(f^[n]) t
  have in_ (n:ℕ):u n∈Icc a b:=maps.iterate n init
  have step (n:ℕ):u (n+1)=f (u n):=Function.iterate_succ_apply' f n t
  have bounded:∃z:ℝ,Tendsto u atTop (𝓝 z):=by
    by_cases B:t≤f t
    · have inc (n:ℕ):u n≤u (n+1):=by
        induction n with
        | zero=>simpa [u] using B
        | succ n ih=>exact (step n).symm ▸ (step (n+1)).symm ▸ order (in_ n) (in_ (n+1)) ih
      exact ⟨_,tendsto_atTop_ciSup (monotone_nat_of_le_succ inc) ⟨b,fun y ⟨n,e⟩=>e ▸ (in_ n).2⟩⟩
    · have dec (n:ℕ):u (n+1)≤u n:=by
        induction n with
        | zero=>simpa [u] using le_of_not_ge B
        | succ n ih=>exact (step n).symm ▸ (step (n+1)).symm ▸ order (in_ (n+1)) (in_ n) ih
      exact ⟨_,tendsto_atTop_ciInf (antitone_nat_of_succ_le dec) ⟨a,fun y ⟨n,e⟩=>e ▸ (in_ n).1⟩⟩
  obtain ⟨z,lim⟩:=bounded
  have Z:z∈Icc a b:=isClosed_Icc.mem_of_tendsto lim (Eventually.of_forall in_)
  have A: Tendsto (fun n=>f (u n)) atTop (𝓝 (f z)):=(cont z Z).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨lim,Eventually.of_forall in_⟩)
  have S:Tendsto (fun n=>u (n+1)) atTop (𝓝 z):=lim.comp (tendsto_add_atTop_nat 1)
  have eq:f z=z:=tendsto_nhds_unique A (S.congr fun n=>step n)
  simpa only [←only z Z eq] using lim

theorem local_cap_attracts {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (S:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) {δ:ℝ} (pos:0<δ)
    (cap:∀t∈Icc (0:ℝ) 1,|t-x|<δ → |f t-x|≤|t-x|):
    ∃e:ℝ,0<e ∧ (∀t∈Icc (x-e) (x+e),f t=t → t=x) ∧
      ∀t∈Icc (x-e) (x+e),Tendsto (fun n:ℕ=>(f^[n]) t) atTop (𝓝 x):=by
  let h:=min δ (min x (1/2-x))
  have hp:0<h:=lt_min pos (lt_min (by linarith [S.1]) (by linarith [S.2]))
  have D:h≤δ:=min_le_left .. 
  have X:h≤x:=(min_le_right ..).trans (min_le_left ..)
  have Y:h≤1/2-x:=(min_le_right ..).trans (min_le_right ..)
  let J:=Icc (x-h/2) (x+h/2)
  have near_ {t:ℝ} (tJ:t∈J):|t-x|≤h/2:=abs_le.mpr ⟨by linarith [tJ.1],by linarith [tJ.2]⟩
  have unit_ {t:ℝ} (tJ:t∈J):t∈Icc (0:ℝ) 1:=⟨by linarith [tJ.1],by linarith [tJ.2]⟩
  have only (t:ℝ) (tJ:t∈J) (ft:f t=t):t=x:=by
    have half:t∈Ioo (0:ℝ) (1/2):=⟨by linarith [tJ.1],by linarith [tJ.2]⟩
    have no:=no_fixed_contact hf half ft
    rcases lt_trichotomy t x with l|l|r
    · exfalso;apply no;right
      filter_upwards [Ioo_mem_nhds (show x-h<t by linarith [tJ.1]) l] with z hz
      have H:=abs_le.mp (cap z ⟨by linarith [hz.1],by linarith [hz.2]⟩
        (abs_lt.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩))
      rw [abs_of_nonpos (sub_nonpos.mpr hz.2.le)] at H
      change f t-t≤f z-z
      linarith only [H.1,ft]
    · exact l
    · exfalso;apply no;left
      filter_upwards [Ioo_mem_nhds r (show t<x+h by linarith [tJ.2])] with z hz
      have H:=abs_le.mp (cap z ⟨by linarith [hz.1],by linarith [hz.2]⟩
        (abs_lt.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩))
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1.le)] at H
      change f z-z≤f t-t
      linarith only [H.2,ft]
  refine ⟨h/2,by positivity,only,?_⟩
  intro t tJ
  apply orbit_to_only_fixed tJ _ (hf.1.mono (fun _ w=>unit_ w))
    (fun _ u _ v H=>Orbit.increasing hf (unit_ u) (unit_ v) H) only
  intro y yJ
  obtain ⟨l,r⟩:=abs_le.mp ((cap y (unit_ yJ) (by linarith only [near_ yJ,hp,D])).trans (near_ yJ))
  exact ⟨by linarith only [l],by linarith only [r]⟩

theorem countable_reversal_attracts {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (count:(lowerFixedSet f).Countable) (rev:reversedRow):
    ∃x∈Ioo (5/12:ℝ) (3/7),f x=x ∧ (∃u:ℕ,x∉bracket u) ∧ ∃e:ℝ,0<e ∧
      (∀t∈Icc (x-e) (x+e),f t=t → t=x) ∧ ∀t∈Icc (x-e) (x+e),
      Tendsto (fun n:ℕ=>(f^[n]) t) atTop (𝓝 x):=by
  obtain ⟨x,S,fx,off,d,dp,cap⟩:=reverse_countable_stable hf count rev
  exact ⟨x,S,fx,off,local_cap_attracts hf S fx dp cap⟩
#print axioms orbit_to_only_fixed
#print axioms local_cap_attracts
#print axioms countable_reversal_attracts
end MinkowskiSeparation.CenterGrowth
