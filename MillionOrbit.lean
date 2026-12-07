import Index1000000
import OrbitBracket
open private OMA.R_oeis_a048820_R1.branch_value OMA.R_oeis_a048820_R1.crossing_preimage from OMAReductions.R_oeis_a048820_R1
namespace MinkowskiMidpoints.IndexRecovery
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh.Orbit
private theorem ordinates {n j : ℕ} {r : Residual} (single : rowsR n=[r]) (ok : valid n j r=true)
    {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Icc (0:ℝ) 1)
    (hit : f x=MinkowskiLocalSlopes.curve x) :
    (j:ℝ)≤2^n*f x ∧ 2^n*f x≤(j:ℝ)+1 := by
  obtain ⟨w,wm,low,high⟩:=CapturedTuple.cover hf hx hit n
  have inrange:=(MinkowskiLocalSlopes.Mesh.live_cell wm).1
  change w∈tupleLayer n at wm
  rw [←tuple_layer_eq,List.mem_map] at wm
  obtain ⟨u,um,rfl⟩:=wm
  have rm:=List.mem_map_of_mem (f:=coordinates n) um
  rw [residual_eq,single,List.mem_singleton] at rm
  have id:=match_cell (u:=u) inrange rm ok
  change (u.j:ℝ) ≤ 2^n*f x at low
  change (2:ℝ)^n*f x ≤ u.j+1 at high
  rw [id] at low high
  exact ⟨low,high⟩

theorem fixed_cell {n j : ℕ} {r : Residual} (single : rowsR n=[r]) (ok : valid n j r=true)
    {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Ioo (0:ℝ) (1/2))
    (fixed : f x=x) :
    ((13*2^n+j:ℕ):ℝ)≤2^(n+5)*x ∧ 2^(n+5)*x≤((13*2^n+j:ℕ):ℝ)+1 := by
  obtain ⟨s,hs,loc,hit⟩:=OMA.R_oeis_a048820_R1.crossing_preimage hf (OMA.half_localization f hf x hx fixed) fixed
  have value:=OMA.R_oeis_a048820_R1.branch_value hf (show s∈Icc (0:ℝ) 1 from ⟨hs.1.le,hs.2.le⟩)
  rw [←loc,fixed] at value
  obtain ⟨l,h⟩:=ordinates single ok hf ⟨hs.1.le,hs.2.le⟩ hit
  have scale:=congrArg ((2:ℝ)^n*·) (show 32*x=13+f s by linarith)
  push_cast
  rw [pow_add]
  norm_num
  constructor <;> nlinarith only [scale,l,h]

private theorem adequate {m k : ℕ} (mem : (k:ℝ)/2^m∈Ioo (5/12:ℝ) (3/7)) :
    0<(k:ℝ)/2^m-1/2^m ∧ (k:ℝ)/2^m+1/2^m<1/2 := by
  have large : 4 ≤ m := by
    by_contra! small
    let v:=k*2^(3-m)
    have poweq : (2:ℝ)^m*2^(3-m)=8 := by rw [←pow_add,show m+(3-m)=3 by omega];norm_num
    have ev : (v:ℝ)=8*((k:ℝ)/2^m) := by
      dsimp [v];push_cast
      rw [←poweq]
      field_simp
    have low : (3:ℝ)<v := by linarith [mem.1]
    have high : (v:ℝ)<4 := by linarith [mem.2]
    have low' : 3<v := by exact_mod_cast low
    have high' : v<4 := by exact_mod_cast high
    omega
  have bound : (16:ℝ)≤2^m := by calc
    (16:ℝ) = 2^4 := by norm_num
    _ ≤ 2^m := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) large
  have e : (1:ℝ)/2^m≤1/16 := by gcongr
  constructor <;> linarith [mem.1,mem.2]

theorem mesh_escape {s m k t j : ℕ} (ms : m ≤ s) (rem : 0<j%2^t) (right : j%2^t+1<2^t)
    {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f)
    (localize : ∀ z∈Ioo (0:ℝ) (1/2), f z=z → (j:ℝ)≤2^(s+t)*z ∧ 2^(s+t)*z≤j+1)
    (mem : (k:ℝ)/2^m∈Ioo (5/12:ℝ) (3/7)) :
    ∃ i : ℕ, 1/2^m < |(f^[i]) ((k:ℝ)/2^m)-(k:ℝ)/2^m| := by
  by_contra! stays
  obtain ⟨l,h⟩:=adequate mem
  obtain ⟨a,ha,b,hb,fa,fb,ar,rb⟩:=bracket hf mem l h stays
  obtain ⟨left,_⟩:=localize a ha fa
  obtain ⟨_,upper⟩:=localize b hb fb
  let K:=2^(s-m)*k
  have scale : (2:ℝ)^(s+t)*((k:ℝ)/2^m)=(2^t*K:ℕ) := by
    have e : s+t=(s-m)+t+m := by omega
    rw [e,pow_add,pow_add]
    dsimp [K];push_cast
    field_simp
  have lb : j≤2^t*K := by
    exact_mod_cast (show (j:ℝ)≤((2^t*K:ℕ):ℝ) from scale ▸ left.trans (mul_le_mul_of_nonneg_left ar (by positivity)))
  have ub : 2^t*K≤j+1 := by
    exact_mod_cast (show ((2^t*K:ℕ):ℝ)≤(j:ℝ)+1 from scale ▸ (mul_le_mul_of_nonneg_left rb (by positivity)).trans upper)
  have eq:=Nat.div_add_mod j (2^t)
  rcases le_or_gt K (j/2^t) with low|high
  · have z:=Nat.mul_le_mul_left (2^t) low
    omega
  · have z:=Nat.mul_le_mul_left (2^t) (Nat.succ_le_of_lt high)
    rw [Nat.mul_succ] at z
    omega

theorem escape_million {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {m k : ℕ} (bound : m ≤ 1000001)
    (mem : (k:ℝ)/2^m∈Ioo (5/12:ℝ) (3/7)) :
    ∃ i : ℕ, 1/2^m < |(f^[i]) ((k:ℝ)/2^m)-(k:ℝ)/2^m| := by
  let J:=13*2^1000000+j1000000
  have mod : J%16=8 := by decide +kernel
  apply mesh_escape (s:=1000001) (t:=4) (j:=J) bound (by change 0<J%16;omega) (by change J%16+1<16;omega) hf _ mem
  intro z hz eq
  exact fixed_cell Batch.Compact.p1000000 index1000000 hf hz eq
end MinkowskiMidpoints.IndexRecovery

