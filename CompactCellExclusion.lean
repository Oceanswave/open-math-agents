import FiniteDiagonalPruning
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set

def cell (n i:ℕ) : Set ℝ := Icc ((i:ℝ)/2^n) (((i:ℝ)+1)/2^n)

theorem mem_cell {n i:ℕ} {z:ℝ} : z∈cell n i ↔ Located n i z:=by
  have pos:0<(2:ℝ)^n:=by positivity
  change _ ≤ z ∧ z ≤ _ ↔ _ ≤ _ ∧ _ ≤ _
  rw [div_le_iff₀ pos,le_div_iff₀ pos,mul_comm z]

/-- Both closed dyadic intervals meet, including when they share an endpoint. -/
def overlaps (n i k j:ℕ) : Prop := i*2^k≤(j+1)*2^n ∧ j*2^n≤(i+1)*2^k
instance (n i k j:ℕ):Decidable (overlaps n i k j):=by unfold overlaps;infer_instance

theorem overlap_iff (n i k j:ℕ) : overlaps n i k j ↔ ∃ z:ℝ,z∈cell n i ∧ z∈cell k j:=by
  have pn:0<(2:ℝ)^n:=by positivity
  have pk:0<(2:ℝ)^k:=by positivity
  have a: ((i:ℝ)/2^n≤((j:ℝ)+1)/2^k) ↔ i*2^k≤(j+1)*2^n:=by
    rw [div_le_div_iff₀ pn pk];norm_cast
  have b: ((j:ℝ)/2^k≤((i:ℝ)+1)/2^n) ↔ j*2^n≤(i+1)*2^k:=by
    rw [div_le_div_iff₀ pk pn];norm_cast
  change (_ ∧ _) ↔ _
  rw [←a,←b]
  constructor
  · rintro ⟨u,v⟩
    exact ⟨max ((i:ℝ)/2^n) ((j:ℝ)/2^k),⟨le_max_left ..,max_le (by gcongr;linarith) v⟩,
      ⟨le_max_right ..,max_le u (by gcongr;linarith)⟩⟩
  · rintro ⟨z,⟨l,r⟩,⟨lx,rx⟩⟩
    exact ⟨l.trans rx,lx.trans r⟩

/-- Uniform eventual exclusion on every compact set disjoint from the fixed points. -/
theorem compact_pruning {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {K:Set ℝ}
    (comp:IsCompact K) (dom:K⊆Icc 0 1) (none:∀ z∈K,f z≠z) :
    ∃ N:ℕ,∀ n≥N,∀ i:ℕ,i<2^n → (∃ z∈K,z∈cell n i) → ¬Live (mesh n i):=by
  have continuous:ContinuousOn (fun z=>|f z-z|) K:=((hf.1.mono dom).sub continuousOn_id).abs
  obtain ⟨gap,pos,lower⟩:=comp.exists_forall_le' continuous (a:=0) (fun z hz=>abs_pos.mpr (sub_ne_zero.mpr (none z hz)))
  have uni:=isCompact_Icc.uniformContinuousOn_of_continuous hf.1
  obtain ⟨δ,dp,close⟩:=Metric.uniformContinuousOn_iff.mp uni (gap/2) (by linarith)
  let s:=min δ (gap/2)
  have sp:0<s:=lt_min dp (by linarith)
  obtain ⟨N,big⟩:=exists_nat_gt (2/s)
  refine ⟨N,?_⟩
  rintro n hn i hi ⟨z,hz,hit⟩ live
  have nn:(N:ℝ)≤n:=by exact_mod_cast hn
  have bound:2/((n:ℝ)+1)<s:=by
    apply (div_lt_iff₀ (by positivity)).mpr
    have b:=(div_lt_iff₀ sp).mp big
    nlinarith only [b,mul_le_mul_of_nonneg_right nn sp.le,sp]
  obtain ⟨l,r⟩:=live_vertex_dist hf hi (mem_cell.mp hit) live
  have d:dist (point n i) z<δ:=by rw [Real.dist_eq];exact (l.trans_lt bound).trans_le (min_le_left ..)
  have near:=close _ (mesh_value hf hi.le).1 z (dom hz) d
  rw [Real.dist_eq,abs_sub_comm] at near
  have one:1/((n:ℝ)+1)≤2/((n:ℝ)+1):=by gcongr <;> norm_num
  have far:|f (point n i)-z|<gap/2:=((r.trans one).trans_lt bound).trans_le (min_le_right ..)
  have tri:=abs_sub_le (f z) (f (point n i)) z
  have gz:=lower z hz
  change gap≤|f z-z| at gz
  linarith only [tri,gz,near,far]

def Clear (k j:ℕ) := ∃ n:ℕ,∀ i:ℕ,i<2^n → overlaps n i k j → ¬Live (mesh n i)

theorem fixed_live {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {z:ℝ} (hz:z∈cell 16 27549)
    (fixed:f z=z) (n:ℕ) : ∃ i:ℕ,i<2^n ∧ z∈cell n i ∧ Live (mesh n i):=by
  have win:=mem_cell.mp hz
  norm_num [Located] at win
  have domain:z∈Icc (0:ℝ) 1:=⟨by linarith [win.1],by linarith [win.2]⟩
  obtain ⟨i,hi,l,r,L,R⟩:=locate hf domain n
  rw [fixed] at L R
  refine ⟨i,hi,mem_cell.mpr ⟨L,R⟩,live_of_track (x:=z) ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩⟩
  · exact (div_le_iff₀ (by exact_mod_cast positive n i : (0:ℝ)<(vertex n i).2)).mp l
  · exact (le_div_iff₀ (by exact_mod_cast positive n (i+1) : (0:ℝ)<(vertex n (i+1)).2)).mp r
  · exact_mod_cast L
  · exact_mod_cast R
  · change 27549*2^n ≤ 65536*(i+1)
    exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right win.1 (by positivity : 0 ≤ (2:ℝ)^n),R] :
      (27549:ℝ)*2^n≤65536*((i:ℝ)+1))
  · change 65536*i ≤ 27550*2^n
    exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right win.2 (by positivity : 0 ≤ (2:ℝ)^n),L] :
      (65536:ℝ)*i≤27550*2^n)

theorem clear_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {k j:ℕ}
    (sub:cell k j⊆cell 16 27549) : Clear k j ↔ ∀ z∈cell k j,f z≠z:=by
  constructor
  · rintro ⟨n,all⟩ z hz fixed
    obtain ⟨i,hi,mem,live⟩:=fixed_live hf (sub hz) fixed n
    exact all i hi ((overlap_iff ..).mpr ⟨z,mem,hz⟩) live
  · intro none
    have domain:cell k j⊆Icc (0:ℝ) 1:=by
      intro z hz
      have h:=mem_cell.mp (sub hz);norm_num [Located] at h
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
    obtain ⟨N,event⟩:=compact_pruning hf (K:=cell k j) isCompact_Icc domain none
    refine ⟨N,?_⟩
    intro i hi overlap
    obtain ⟨z,small,big⟩:=(overlap_iff ..).mp overlap
    exact event N le_rfl i hi ⟨z,big,small⟩
#print axioms compact_pruning
#print axioms clear_iff
end MinkowskiSeparation.Bisection

