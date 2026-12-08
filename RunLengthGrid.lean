import RunLengthContinuant
namespace MinkowskiSeparation.RunGrowth.Continuant
def lengthTable : Array ℕ := #[0,81,162,205,241,271,296,319,339,357,373,388,402,415,427,439,449,460,469,478,487,495,503,511,518,525,532,539,545,551,557,563,568,574,579,584,589,594,598,603,607,612,616,620,624,628,632,636,640,644,647,651,654,658,661,664,667,671,674,677,680,683,686,689,691]
def lengthUnits (r:ℕ):ℕ:=lengthTable[min r 64]!
def rationalGain (r:ℕ):ℚ:=
  if r=1 then (124544/100000:ℚ)^2 else if r=2 then (124544/100000:ℚ)^4 else ((r:ℚ)+173205/100000)/(124546/100000:ℚ)^2
private theorem table_valid:∀ r:Fin 65,0<r.val → (2:ℚ)^lengthUnits r.val ≤ (rationalGain r.val)^128:=by decide +kernel

theorem rational_gain_le {r:ℕ} (rp:0<r):(rationalGain r:ℝ)≤lengthGain r:=by
  obtain ⟨lo,hi,_,_,_,_,_,_⟩:=parameter_intervals
  have sp:0<sharpRate:=lt_of_lt_of_le (by norm_num : (0:ℝ)<124544/100000) lo
  have root:(173205/100000:ℝ)≤Real.sqrt 3:=by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤3),Real.sqrt_nonneg 3]
  by_cases a:r=1
  · simp [rationalGain,lengthGain,a];exact pow_le_pow_left₀ (by norm_num) lo 2
  by_cases b:r=2
  · simp [rationalGain,lengthGain,b];exact pow_le_pow_left₀ (by norm_num) lo 4
  simp only [rationalGain,lengthGain,if_neg a,if_neg b]
  push_cast
  exact div_le_div₀ (by positivity) (by linarith only [root]) (pow_pos sp 2) (pow_le_pow_left₀ sp.le hi 2)

theorem grid_gain {r:ℕ} (rp:0<r):(2:ℝ)^lengthUnits r≤(lengthGain r)^128:=by
  let t:=min r 64
  have tp:0<t:=lt_min rp (by decide)
  have fit:t<65:=(min_le_right _ _).trans_lt (by decide)
  have line:=table_valid ⟨t,fit⟩ tp
  have base:(2:ℝ)^lengthUnits t≤(rationalGain t:ℝ)^128:=by exact_mod_cast line
  have nonneg:0≤(rationalGain t:ℝ):=by unfold rationalGain;split <;> first | split <;> push_cast <;> positivity | push_cast <;> positivity
  have mono:lengthGain t≤lengthGain r:=by
    by_cases h:r≤64
    · simp [t,min_eq_left h]
    · have eq:t=64:=min_eq_right (by omega)
      simp only [eq,lengthGain,show (64:ℕ)≠1 by decide,show (64:ℕ)≠2 by decide,show r≠1 by omega,show r≠2 by omega,if_false]
      gcongr;exact_mod_cast (by omega : 64≤r)
  have id:lengthUnits t=lengthUnits r:=by simp [lengthUnits,t,min_assoc]
  rw [←id]
  exact base.trans (pow_le_pow_left₀ nonneg ((rational_gain_le tp).trans mono) 128)

def lengthScore (rs:List ℕ):ℕ:=(rs.map lengthUnits).sum

theorem grid_word (rs:List ℕ) (pos:∀r∈rs,0<r):(2:ℝ)^lengthScore rs≤((den rs).1:ℝ)^128:=by
  have bound:(2:ℝ)^lengthScore rs≤(rs.map lengthGain).prod^128:=by
    induction rs with
    | nil=>simp [lengthScore]
    | cons r rs ih=>
      have h:=grid_gain (pos _ List.mem_cons_self)
      have tail:=ih (fun k hk=>pos _ (List.mem_cons_of_mem _ hk))
      simpa only [lengthScore,List.map_cons,List.sum_cons,pow_add,List.prod_cons,mul_pow] using mul_le_mul h tail (by positivity) (pow_nonneg (gain_pos (pos _ List.mem_cons_self)).le 128)
  have base:0≤(rs.map lengthGain).prod:=List.prod_nonneg (fun x hx=>by obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hx;exact (gain_pos (pos _ hr)).le)
  exact bound.trans (pow_le_pow_left₀ base (length_product_bound rs pos) 128)
#print axioms grid_gain
#print axioms grid_word
end MinkowskiSeparation.RunGrowth.Continuant
