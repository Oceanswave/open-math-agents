import OddPartReversalObstruction
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh

noncomputable def rowAngle (d i:ℕ) (s:Bool):ℝ:=
  let x:ℝ:=den d i
  let y:ℝ:=den d (i+1)
  (if s then y else x)/(x+y)

def rowCode (i:ℕ) (s:Bool):ℤ:=if s then i else -1-i
def suffixMap (bit:Bool) (v:ℚ):ℚ:=if bit then v/(1+v) else 1/(2-v)
noncomputable def suffixMapR (bit:Bool) (v:ℝ):ℝ:=if bit then v/(1+v) else 1/(2-v)

def phaseBand:ℕ→ℤ→ℚ×ℚ
  | 0,_=>(0,1)
  | l+1,i=>
    let band:=phaseBand l (i/2)
    (suffixMap (i%2==1) band.1,suffixMap (i%2==1) band.2)

theorem cast_suffixMap (bit:Bool) (v:ℚ):(suffixMap bit v:ℝ)=suffixMapR bit v:=by cases bit <;> simp [suffixMap,suffixMapR]

private theorem map_bounds {l x u:ℝ} (b:Bool) (lp:0≤l) (lx:l≤x) (xu:x≤u) (up:u≤1):
    0 ≤ suffixMapR b l ∧ suffixMapR b l ≤ suffixMapR b x ∧ suffixMapR b x ≤ suffixMapR b u ∧ suffixMapR b u≤1:=by
  have M (a d:ℝ) (ap:0≤a) (ad:a≤d) (dp:d≤1):suffixMapR b a ≤ suffixMapR b d:=by
    cases b
    · exact one_div_le_one_div_of_le (by linarith) (by linarith)
    · change a/(1+a)≤d/(1+d)
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  have lo:=M 0 l (by norm_num) lp (by linarith only [lx,xu,up])
  have hi:=M u 1 (by linarith only [lp,lx,xu]) up (by norm_num)
  exact ⟨((show 0 ≤ suffixMapR b 0 by cases b <;> norm_num [suffixMapR]).trans lo),
    M l x lp lx (xu.trans up),M x u (lp.trans lx) xu up,
    (hi.trans (show suffixMapR b 1≤1 by cases b <;> norm_num [suffixMapR]))⟩

theorem rowAngle_bounds (d i:ℕ) (s:Bool):0≤rowAngle d i s ∧ rowAngle d i s≤1:=by
  have x:0<(den d i:ℝ):=by exact_mod_cast positive d i
  have y:0<(den d (i+1):ℝ):=by exact_mod_cast positive d (i+1)
  cases s <;> simp only [rowAngle,Bool.false_eq_true,if_false,if_true] <;>
    exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

theorem row_children (d j:ℕ) (s a:Bool):
    let i:=2*j+(if a then 1 else 0)
    let bit:Bool:=if s then a else !a
    rowAngle (d+1) i s=suffixMapR bit (rowAngle d j s) ∧ rowCode i s=2*rowCode j s+(if bit then (1:ℤ) else 0):=by
  let x:ℝ:=den d j
  let y:ℝ:=den d (j+1)
  have X:0<x:=by dsimp [x];exact_mod_cast positive _ _
  have Y:0<y:=by dsimp [y];exact_mod_cast positive _ _
  have ev (i:ℕ):den (d+1) (2*i)=den d i:=by simp [den,even_vertex]
  have md:den (d+1) (2*j+1)=den d j+den d (j+1):=by simp [den,odd_vertex,add]
  have en:den (d+1) (2*j+1+1)=den d (j+1):=by rw [show 2*j+1+1=2*(j+1) by omega,ev]
  cases s <;> cases a <;> dsimp only <;> constructor
  all_goals first
    | simp [rowCode] <;> omega
    | simp only [rowAngle,suffixMapR,Bool.false_eq_true,if_false,if_true,Nat.add_zero,ev,md,en,Nat.cast_add,Bool.not_true,Bool.not_false,show (den d j:ℝ)=x from rfl,show (den d (j+1):ℝ)=y from rfl]
      field_simp <;> ring_nf <;> field_simp <;> ring

theorem row_phase_band {l d:ℕ} (room:l≤d) (i:ℕ) (s:Bool):
    let B:=phaseBand l (rowCode i s)
    0≤(B.1:ℝ) ∧ (B.1:ℝ)≤rowAngle d i s ∧ rowAngle d i s≤(B.2:ℝ) ∧ (B.2:ℝ)≤1:=by
  induction l generalizing d i with
  | zero=>simpa [phaseBand] using rowAngle_bounds d i s
  | succ l ih=>
    obtain ⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
    let j:=i/2
    let a:=i%2==1
    let b:=if s then a else !a
    have idx:2*j+(if a then 1 else 0)=i:=by dsimp [a,j];split <;> simp_all <;> omega
    have H:=row_children d j s a
    dsimp only at H
    rw [idx] at H
    change rowAngle (d+1) i s=suffixMapR b (rowAngle d j s) ∧ rowCode i s=2*rowCode j s+(if b then (1:ℤ) else 0) at H
    have digit:rowCode i s %2=(if b then 1 else 0):=by rw [H.2];by_cases b=true <;> simp_all
    have half:rowCode i s /2=rowCode j s:=by rw [H.2];split <;> omega
    have test:(rowCode i s%2==1)=b:=by rw [digit];by_cases b=true <;> simp_all
    obtain ⟨p,f,g,q⟩:=ih (by omega : l≤d) j
    have bounds:=map_bounds b p f g q
    change 0≤_ ∧ _≤rowAngle (d+1) i s ∧ rowAngle (d+1) i s≤_ ∧ _≤1
    rw [H.1]
    simpa only [phaseBand,half,test,cast_suffixMap] using bounds

#print axioms row_phase_band
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
