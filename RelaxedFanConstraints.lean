import FanLinearCertificates
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan

def oldCut (c lo hi:ℚ) (k:ℕ):Inequality:=
  ⟨(hi+k)^2,(hi+k)^2/2^k,lo+k+c⟩
def newCut (c lo hi:ℚ) (k:ℕ):Inequality:=
  ⟨-(lo+k)^2,-(lo+k)^2/2^k,c-hi-k⟩
def oppositeCut (c lo hi:ℚ) (positive:Bool):Inequality:=
  if positive then ⟨-(1-hi)^2,(1-lo)^2,1-hi+c⟩ else ⟨(1-lo)^2,-(1-hi)^2,c-(1-lo)⟩
def fanTable (c:ℚ) (t:ℕ) (positive future:Bool) (lo hi:ℚ):List Inequality:=
  [⟨1,0,c⟩,⟨0,1,0⟩,newCut c lo hi t,oppositeCut c lo hi positive,
    if future then oldCut c lo hi 6 else newCut c lo hi 6] ++ (List.range t).map (oldCut c lo hi)

theorem oldCut_valid {θ z M:ℝ} {c lo hi:ℚ} {k:ℕ} (zp:0≤z) (mp:0≤M)
    (tp:0≤θ) (low:(lo:ℝ)≤θ) (high:θ≤hi) (h:c≤fanError θ z M k):(oldCut c lo hi k).holds z M:=by
  have sq: (θ+k)^2≤((hi:ℝ)+k)^2:=pow_le_pow_left₀ (add_nonneg tp (Nat.cast_nonneg _)) (by linarith) _
  have up:=mul_le_mul_of_nonneg_right sq (add_nonneg zp (div_nonneg mp (by positivity : (0:ℝ)≤2^k)))
  simp only [oldCut,Inequality.holds,Rat.cast_pow,Rat.cast_add,Rat.cast_natCast,Rat.cast_div,Rat.cast_ofNat]
  unfold fanError at h;rw [div_mul_eq_mul_div,mul_div_assoc]
  linarith only [up,h,low]

theorem newCut_valid {θ z M:ℝ} {c lo hi:ℚ} {k:ℕ} (zp:0≤z) (mp:0≤M)
    (lp:0≤(lo:ℝ)) (low:(lo:ℝ)≤θ) (high:θ≤hi) (h:fanError θ z M k ≤ -c):(newCut c lo hi k).holds z M:=by
  have sq: ((lo:ℝ)+k)^2≤(θ+k)^2:=pow_le_pow_left₀ (add_nonneg lp (Nat.cast_nonneg _)) (by linarith) _
  have up:=mul_le_mul_of_nonneg_right sq (add_nonneg zp (div_nonneg mp (by positivity : (0:ℝ)≤2^k)))
  simp only [newCut,Inequality.holds,Rat.cast_pow,Rat.cast_add,Rat.cast_sub,Rat.cast_neg,Rat.cast_natCast,Rat.cast_div,Rat.cast_ofNat]
  unfold fanError at h;rw [div_mul_eq_mul_div,mul_div_assoc]
  linarith only [up,h,high]

theorem opposite_valid {θ z M:ℝ} {c lo hi:ℚ} (zp:0≤z) (mp:0≤M)
    (low:(lo:ℝ)≤θ) (high:θ≤hi) (hp:(hi:ℝ)≤1) (p:Bool)
    (h:if p then c≤fanError (1-θ) (-z) M 0 else fanError (1-θ) (-z) M 0 ≤ -c):
    (oppositeCut c lo hi p).holds z M:=by
  have L: (1-(hi:ℝ))^2≤(1-θ)^2:=pow_le_pow_left₀ (by linarith) (by linarith) _
  have U: (1-θ)^2≤(1-(lo:ℝ))^2:=pow_le_pow_left₀ (by linarith) (by linarith) _
  cases p <;> simp only [Bool.false_eq_true,if_false,if_true,fanError,Nat.cast_zero,add_zero,pow_zero,div_one] at h
  all_goals simp only [oppositeCut,Bool.false_eq_true,if_false,if_true,Inequality.holds,Rat.cast_pow,Rat.cast_add,Rat.cast_sub,Rat.cast_neg,Rat.cast_one]
  · linarith only [h,mul_le_mul_of_nonneg_right L mp,mul_le_mul_of_nonneg_right U zp,low]
  · linarith only [h,mul_le_mul_of_nonneg_right U mp,mul_le_mul_of_nonneg_right L zp,high]

theorem table_realizable {c:ℚ} (cp:0≤(c:ℝ)) {θ z M:ℝ} {t:ℕ} (data:FirstFanData c θ z M t):
    ∃p s:Bool,∀lo hi:ℚ,0≤(lo:ℝ) → (lo:ℝ)≤θ → θ≤hi → (hi:ℝ)≤1 → ∀v∈fanTable c t p s lo hi,v.holds z M:=by
  obtain ⟨p,opp⟩:∃p:Bool,if p then c≤fanError (1-θ) (-z) M 0 else fanError (1-θ) (-z) M 0≤ -c:=by
    rcases le_abs.mp (data.opposite 0) with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,by change _≤_;linarith only [h]⟩
  obtain ⟨s,fut⟩:∃s:Bool,if s then c≤fanError θ z M 6 else fanError θ z M 6≤ -c:=by
    rcases le_abs.mp (data.same 6) with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,by change _≤_;linarith only [h]⟩
  refine ⟨p,s,?_⟩
  intro lo hi lp low high hp v mem
  have zp:=cp.trans data.center
  have mp:=data.mass_pos.le
  simp only [fanTable,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map,List.mem_range] at mem
  rcases mem with (rfl|rfl|rfl|rfl|rfl)|⟨k,lt,rfl⟩
  · simpa [Inequality.holds] using data.center
  · simpa [Inequality.holds] using mp
  · exact newCut_valid zp mp lp low high data.new_
  · exact opposite_valid zp mp low high hp p opp
  · cases s
    · exact newCut_valid zp mp lp low high fut
    · exact oldCut_valid zp mp data.theta_pos.le low high fut
  · exact oldCut_valid zp mp data.theta_pos.le low high (data.old _ lt)

#print axioms table_realizable
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

