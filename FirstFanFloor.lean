import BirthFanScale
import EighthFanObstruction
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh

theorem first_fan (rev:reversedRow): ∃ b h u:ℕ,∃ side:Bool,inner b h ∧
    edgeAt b h side (u+1) ∧ ∀ l≤u,¬edgeAt b h side l := by
  classical
  obtain ⟨n,i,v⟩:=integer_row_adjacent.mp rev
  obtain ⟨j,_,_,good⟩:=edge_at_all_depths v 5
  have ex:∃ k:ℕ,∃ j:ℕ,reversedEdge (5+k) j:=⟨n,j,Nat.add_comm n 5 ▸ good⟩
  obtain ⟨j,yes⟩:=Nat.find_spec ex
  obtain ⟨b,h,t,side,w,tp,eq,hit⟩:=older_anchor yes
  obtain ⟨u,rfl⟩:=Nat.exists_eq_succ_of_ne_zero tp.ne'
  refine ⟨b,h,u,side,w,hit,?_⟩
  intro l le early
  have prev:b+1+l < Nat.find ex:=by omega
  apply Nat.find_min ex prev
  unfold edgeAt level at early
  exact ⟨_,by simpa only [Nat.add_assoc] using early⟩

def vertexFloor : Prop := ∀ k j:ℕ,13*2^k≤j → j≤14*2^k →
    (1:ℝ)/8≤(den (5+k) j:ℝ)^2*|disp (5+k) j|

theorem scaled_floor (all_:vertexFloor) {b h:ℕ} (w:inner b h) (s:Bool) (t:ℕ):
    (1:ℝ)/8≤|(den (level b+t) (neighborAt h s t):ℝ)^2*neighborDisp b h s t| := by
  obtain ⟨lo,hi⟩:=fan_in_seed w s t
  have a:=all_ _ _ lo hi
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  cases s <;> simpa only [neighborDisp,Bool.false_eq_true,if_false,if_true,abs_neg,level,Nat.add_assoc] using a

theorem scaled_signs (all_:vertexFloor) {b h u:ℕ} {s:Bool} (w:inner b h)
    (hit:edgeAt b h s (u+1)) (first:∀ l≤u,¬edgeAt b h s l):
    1/8≤z b h s ∧
    (let r:=θ b h s+u;let H:=mass b h/2^u
     ceilingAt r (z b h s) H ∧ ∀ j≤u,floorAt r (z b h s) H j) := by
  let r:=θ b h s+u
  let H:=mass b h/2^u
  have qp:0<(qden b h:ℝ):=by exact_mod_cast positive (level b) (anchor h)
  have θp:=(theta_bounds b h s).1
  obtain ⟨center,high⟩:=(edgeAt_iff w s (u+1)).mp hit
  have floorC:=all_ (b+1) (anchor h) w.1.le w.2.le
  have absC:|signedDisp b h s|=|disp (level b) (anchor h)|:=by cases s <;> simp [signedDisp]
  change 1/8≤(qden b h:ℝ)^2*|disp (level b) (anchor h)| at floorC
  rw [←absC,abs_of_pos center] at floorC
  refine ⟨floorC,?_,?_⟩
  · have neg:neighborDisp b h s (u+1)<0:=by rw [neighbor_sign w];linarith only [high]
    have nonpos:(den (level b+(u+1)) (neighborAt h s (u+1)):ℝ)^2*neighborDisp b h s (u+1)≤0:=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) neg.le
    have F:=scaled_floor all_ w s (u+1)
    rw [abs_of_nonpos nonpos,scaled w] at F
    have D:0<r+1:=by dsimp[r];positivity
    have m:mass b h/2^(u+1)=H/2:=by dsimp[H];rw [pow_succ,div_div]
    have e:θ b h s+(u+1:ℕ)=r+1:=by dsimp[r];push_cast;ring
    rw [e,m] at F
    have div:1/8/(r+1)^2≤1/(r+1)-(z b h s+H/2):=(div_le_iff₀ (sq_pos_of_pos D)).mpr (by linarith only [F])
    have id:1/8/(r+1)^2=1/(8*(r+1)^2):=div_div ..
    change ceilingAt r (z b h s) H
    unfold ceilingAt;rw [id] at div;linarith only [div]
  · intro j le
    let l:=u-j
    have room:l+j=u:=by dsimp[l];omega
    have neg:0≤neighborDisp b h s l:=by
      by_contra! small
      apply first l (by omega)
      apply (edgeAt_iff w s l).mpr
      rw [neighbor_sign w] at small
      exact ⟨center,by linarith only [small]⟩
    have F:=scaled_floor all_ w s l
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) neg),scaled w] at F
    have e:θ b h s+(l:ℝ)=r-j:=by
      have eq:(l:ℝ)+j=u:=by exact_mod_cast room
      dsimp[r];linarith only [eq]
    have D:0<r-j:=e ▸ add_pos_of_pos_of_nonneg θp (Nat.cast_nonneg l)
    have m:mass b h/2^l=2^j*H:=by
      dsimp[H];rw [←room,pow_add];field_simp
    rw [e,m] at F
    have div:1/8/(r-j)^2≤z b h s+2^j*H-1/(r-j):=(div_le_iff₀ (sq_pos_of_pos D)).mpr (by linarith only [F])
    rw [div_div] at div
    change floorAt r (z b h s) H j
    unfold floorAt;linarith only [div]

theorem no_reversal_of_floor (all_:vertexFloor):¬reversedRow:=by
  intro rev
  obtain ⟨b,h,u,s,w,hit,old⟩:=first_fan rev
  obtain ⟨floorC,new_,prior⟩:=scaled_signs all_ w hit old
  obtain ⟨θp,θs⟩:=theta_bounds b h s
  obtain ⟨eu,l,r⟩:=ancestor_window θp θs rfl floorC new_ prior
  subst u
  let e:=1-θ b h s
  let H:=mass b h/2^3
  have ep:0<e:=sub_pos.mpr θs
  have es:e<1/7:=by dsimp[e];norm_num at l;linarith only [l]
  have Hp:0<H:=div_pos (mass_pos b h) (by norm_num)
  have eq:θ b h s+(3:ℕ)=4-e:=by dsimp[e];norm_num;ring
  have old3:=prior 3 le_rfl
  rw [eq] at new_ old3
  have gap_:=opposite_small ep es Hp (by linarith only [floorC] : 0<z b h s) new_ old3
  have F:=scaled_floor all_ w (!s) 0
  rw [scaled w] at F
  obtain ⟨comp,other⟩:=complementary b h s
  rw [comp,other] at F
  change 1/8≤|(e+(0:ℕ))^2*(-z b h s+mass b h/2^0-1/(e+(0:ℕ)))| at F
  norm_num only [Nat.cast_zero,add_zero,pow_zero,div_one] at F
  have hm:mass b h=8*H:=by dsimp[H];ring
  rw [hm] at F
  have diff:e^2*(-z b h s+8*H-1/e)= -(e+e^2*(z b h s-8*H)):=by field_simp [ep.ne'];ring
  rw [diff,abs_neg] at F
  exact (not_lt_of_ge F) gap_

#print axioms first_fan
#print axioms scaled_signs
#print axioms no_reversal_of_floor
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

