import RationalOrbitAmplification
import LiouvilleNine
namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set Filter
open scoped Topology

theorem exceptional_limit {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a:ℝ}
    (near:a∈Ioo (5/12:ℝ) (3/7)) (start:SmallStep f 0 a):
    ∃ x∈Ioo (0:ℝ) (1/2),f x=x ∧ Liouville x ∧ Tendsto (fun n:ℕ=>(f^[n]) a) atTop (𝓝 x) ∧
      ∀ n:ℕ,|x-(f^[n]) a|≤2*|f ((f^[n]) a)-(f^[n]) a|:=by
  let u:=fun n:ℕ=>(f^[n]) a
  have step (n:ℕ):u (n+1)=f (u n):=Function.iterate_succ_apply' f n a
  have good (n:ℕ):SmallStep f n (u n):=by
    induction n with
    | zero=>exact start
    | succ n ih=>rw [step];exact (amplify_step hf ih).1
  let D:=fun n:ℕ=>dist (u n) (u (n+1))
  have Dval (n:ℕ):D n=|f (u n)-u n|:=by dsimp only [D];rw [Real.dist_eq,step,abs_sub_comm]
  have halve (n:ℕ):D (n+1)≤D n*(1/2):=by
    rw [Dval,Dval,step]
    simpa only [div_eq_mul_inv,one_mul] using (amplify_step hf (good n)).2
  have bound (n k:ℕ):D (k+n)≤D n*(1/2)^k:=by
    induction k with
    | zero=>simp
    | succ k ih=>
      rw [show k+1+n=k+n+1 by omega,pow_succ,←mul_assoc]
      exact (halve (k+n)).trans (mul_le_mul_of_nonneg_right ih (by norm_num))
  obtain ⟨x,conv⟩:=cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (f:=u) (1/2) (D 0) (by norm_num) (fun n=>by simpa only [Nat.add_zero] using bound 0 n))
  have approx (n:ℕ):|x-u n|≤2*|f (u n)-u n|:=by
    have e:=dist_le_of_le_geometric_of_tendsto₀ (f:=fun k=>u (k+n)) (1/2) (D n) (by norm_num)
      (fun k=>by simpa only [show k+1+n=k+n+1 by omega] using bound n k) (conv.comp (tendsto_add_atTop_nat n))
    rw [Nat.zero_add,Real.dist_eq,abs_sub_comm,Dval] at e
    convert e using 1 <;> ring
  have first:=approx 0
  change |x-a|≤2*|f a-a| at first
  obtain ⟨p,q,pp,pq,_,_,small⟩:=start
  have q2:(2:ℝ)≤q:=by exact_mod_cast (show 2≤q by omega)
  have cap:1/(8*(q:ℝ)^(0+3))≤1/64:=by
    change 1/(8*(q:ℝ)^3)≤1/64
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ)<64)
    have z:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) q2 3
    norm_num at z
    linarith only [z]
  have d:=abs_le.mp first
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [near.1,small.trans_le cap],by linarith [near.2,small.trans_le cap]⟩
  have unit (n:ℕ):u n∈Icc (0:ℝ) 1:=by
    obtain ⟨P,Q,pp,pq,_,eq,_⟩:=good n
    have pos:0<(Q:ℝ):=by exact_mod_cast pp.trans pq
    rw [eq]
    exact ⟨by positivity,(div_le_one pos).mpr (by exact_mod_cast pq.le)⟩
  have shifted:Tendsto (fun n=>f (u n)) atTop (𝓝 x):=by
    simpa only [Function.comp_def,step] using conv.comp (tendsto_add_atTop_nat 1)
  have cont:=(hf.1 x ⟨half.1.le,by linarith [half.2]⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨conv,Eventually.of_forall unit⟩)
  have fx:f x=x:=tendsto_nhds_unique cont shifted
  have irr:=Orbit.left_irrational hf half fx
  refine ⟨x,half,fx,?_,conv,approx⟩
  intro n
  obtain ⟨P,Q,pp,pq,_,eq,sm⟩:=good n
  have qp:0<(Q:ℝ):=by exact_mod_cast pp.trans pq
  have one:1≤(Q:ℝ):=by exact_mod_cast (show 1≤Q by omega)
  have size:(Q:ℝ)^n≤(Q:ℝ)^(n+3):=pow_le_pow_right₀ one (by omega)
  have sep:1/(8*(Q:ℝ)^(n+3))≤(1/(Q:ℝ)^n)/8:=by
    rw [div_div,mul_comm ((Q:ℝ)^n)]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left size (by norm_num))
  refine ⟨P,Q,by exact_mod_cast (show 1<Q by omega),?_,?_⟩
  · push_cast
    intro same
    exact irr ⟨(P:ℚ)/Q,by push_cast;exact same.symm⟩
  · push_cast
    have pos:0<1/(Q:ℝ)^n:=by positivity
    have ne:=approx n
    rw [eq] at ne sm
    linarith only [pos,ne,sm.trans_le sep]

#print axioms exceptional_limit
end MinkowskiSeparation.MixedGrowth

