import RelativeRowWork
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth.Chords

theorem dyadic_in_gap (h:ℕ) {a b:ℝ} (az:0≤a) (bo:b≤1) (gap:a+1/2^h<b):
    ∃j:ℕ,j≤2^h ∧ a<(j:ℝ)/2^h ∧ (j:ℝ)/2^h<b:=by
  let M:ℝ:=2^h
  have P:0<M:=by positivity
  let j:=⌊a*M⌋₊+1
  have low:a*M<(j:ℝ):=by simpa [j] using Nat.lt_floor_add_one (a*M)
  have high:(j:ℝ)≤a*M+1:=by simpa [j] using add_le_add_right (Nat.floor_le (mul_nonneg az P.le)) 1
  have top:(a+1/M)*M=a*M+1:=by field_simp
  have g:(j:ℝ)<b*M:=high.trans_lt (top ▸ mul_lt_mul_of_pos_right gap P)
  have bound:j≤2^h:=by exact_mod_cast (g.le.trans (mul_le_of_le_one_left P.le bo) : (j:ℝ)≤(2:ℝ)^h)
  exact ⟨j,bound,(lt_div_iff₀ P).mpr low,(div_lt_iff₀ P).mpr g⟩

theorem gap_crossing {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (h:ℕ) {t:ℝ} (T:t∈Icc (0:ℝ) 1):
    (f t+1/2^h<t → crossing true h t) ∧ (t+1/2^h<f t → crossing false h (-t)):=by
  have F:f t∈Icc (0:ℝ) 1:=unit_iterate hf T 1
  have ord:=mono_strict hf
  constructor
  · intro gap
    obtain ⟨j,fit,low,hi⟩:=dyadic_in_gap h F.1 T.2 gap
    obtain ⟨dom,eq⟩:=mesh_value hf fit
    exact ⟨j,fit,hi,(ord.lt_iff_lt T dom).mp (low.trans_eq eq.symm)⟩
  · intro gap
    obtain ⟨j,fit,low,hi⟩:=dyadic_in_gap h T.1 F.2 gap
    obtain ⟨dom,eq⟩:=mesh_value hf fit
    exact ⟨j,fit,neg_lt_neg low,neg_lt_neg ((ord.lt_iff_lt dom T).mp (eq.trans_lt hi))⟩

theorem fast_iff_cover {x y:ℚ} (X:x∈Icc (0:ℚ) 1) (Y:y∈Icc (0:ℚ) 1) (up:Bool) (h:ℕ):
    fastSweep up h x y=true ↔ rowCover up h x y:=by
  rw [fast_sweep_eq up h x y X Y,sweep_correct,←events_local,←row_cover_events]

theorem failed_pair_precision {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (h:ℕ) {a b:ℚ}
    (A:a∈Icc (0:ℚ) 1) (B:b∈Icc (0:ℚ) 1)
    (down:fastSweep true h b a=false) (up:fastSweep false h a b=false):
    ∃t∈Icc (a:ℝ) b,|f t-t|≤1/2^h:=by
  let e:ℝ:=1/2^h
  have ep:0≤e:=by dsimp [e];positivity
  have sub:Icc (a:ℝ) b⊆Icc (0:ℝ) 1:=fun t ht=>⟨(show 0≤(a:ℝ) by exact_mod_cast A.1).trans ht.1,ht.2.trans (by exact_mod_cast B.2)⟩
  have nlo:¬∀t∈Icc (a:ℝ) b,f t+e<t:=by
    intro all_
    have yes:rowCover true h b a:=fun t ht=>(gap_crossing hf h (sub ht)).1 (all_ t ht)
    simpa [down] using (fast_iff_cover B A true h).mpr yes
  have nhi:¬∀t∈Icc (a:ℝ) b,t+e<f t:=by
    intro all_
    have yes:rowCover false h a b:=by
      intro u hu
      change -↑b≤u ∧ u≤-↑a at hu
      have T:-u∈Icc (a:ℝ) b:=⟨by linarith only [hu.2],by linarith only [hu.1]⟩
      change crossing false h u
      simpa only [neg_neg] using (gap_crossing hf h (sub T)).2 (all_ _ T)
    simpa [up] using (fast_iff_cover A B false h).mpr yes
  push Not at nlo nhi
  obtain ⟨x,hx,valx⟩:=nlo
  obtain ⟨y,hy,valy⟩:=nhi
  by_cases X:f x-x≤e
  · exact ⟨x,hx,abs_le.mpr ⟨by linarith only [valx],X⟩⟩
  by_cases Y:-e≤f y-y
  · exact ⟨y,hy,abs_le.mpr ⟨Y,by linarith only [valy]⟩⟩
  have cont:ContinuousOn (fun t=>f t-t) (Icc (a:ℝ) b):=(hf.1.mono sub).sub continuousOn_id
  have C:= (isPreconnected_Icc.image _ cont).ordConnected
  have zz:(0:ℝ)∈(fun t=>f t-t) '' Icc (a:ℝ) b:=
    C.out ⟨y,hy,rfl⟩ ⟨x,hx,rfl⟩ ⟨by dsimp;linarith,by dsimp;linarith⟩
  obtain ⟨z,hz,eq⟩:=zz
  exact ⟨z,hz,by change f z-z=0 at eq;rw [eq,abs_zero];exact ep⟩
#print axioms dyadic_in_gap
#print axioms gap_crossing
#print axioms failed_pair_precision
end MinkowskiSeparation.LevelTest
