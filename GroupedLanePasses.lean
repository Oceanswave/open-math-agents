import PackedLaneMoment
namespace FourthKernel.Moments
open PrimeFourthFields PrimeFourthWide

def grouped : ℕ→List ℕ→List ℕ
  | 0,v=>v
  | d+1,v=>grouped d (groupLanes v)

theorem grouped_sum_all (d:ℕ) (v:List ℕ):(grouped d v).sum=v.sum:=by
  induction d generalizing v with
  | zero=>rfl
  | succ d ih=>rw [grouped,ih];exact grouped_sum _

theorem grouped_weight (d:ℕ) (v:List ℕ) (g:ℕ→ℕ):
    linearWeight (fun i=>g (i/2^d)) 0 v=linearWeight g 0 (grouped d v):=by
  induction d generalizing v with
  | zero=>simp [grouped]
  | succ d ih=>
    have alt:(fun i:ℕ=>g (i/2^(d+1)))=fun i:ℕ=>g ((i/2)/2^d):=by
      funext i;rw [Nat.div_div_eq_div_mul,pow_succ,mul_comm (2^d)]
    rw [alt,grouped,←ih (groupLanes v)]
    exact group_weight (fun i=>g (i/2^d)) v 0

theorem grouped_pack (d w:ℕ) (pos:0<w) (v:List ℕ) (fit:∀ a∈v,a<2^w):
    stages d w v.length (pack (2^w) v)=pack (2^(2^d*w)) (grouped d v):=by
  induction d generalizing v w with
  | zero=>simp [stages,grouped]
  | succ d ih=>
    let z:=groupLanes v
    have len:z.length=(v.length+1)/2:=by simp [z,groupLanes,pairs_size]
    have next:∀ a∈z,a<2^(2*w):=by
      intro a h
      obtain ⟨⟨l,r⟩,mem,rfl⟩:=List.mem_map.mp h
      obtain ⟨hl,hr⟩:=pairs_bound (Nat.two_pow_pos w) fit _ mem
      change l+r<2^(2*w)
      have two:2≤2^w:=Nat.le_self_pow (by omega) 2
      have mult:=Nat.mul_le_mul_right (2^w) two
      rw [two_mul,pow_add]
      change l<2^w at hl;change r<2^w at hr;omega
    have step:broad w ((v.length+1)/2) (pack (2^w) v)=pack (2^(2*w)) z:=by
      rw [show broad w ((v.length+1)/2) (pack (2^w) v)=combine w ((v.length+1)/2) (pack (2^w) v) by simp only [broad,combine,stripe_closed,widePow_eq],
        ←pairs_size,←regroup w v]
      exact combine_pairs _ _ (pairs_bound (Nat.two_pow_pos w) fit)
    rw [stages,step,←len,ih (2*w) (by omega) z next,grouped,pow_succ,mul_assoc]

theorem length_weight_bound (v:List ℕ) (n:ℕ):
    linearWeight id n v≤(n+v.length)*v.sum:=by
  induction v generalizing n with
  | nil=>simp [linearWeight]
  | cons a v ih=>
    simp only [linearWeight,id_eq,List.sum_cons,List.length_cons]
    have z:=ih (n+1)
    have t:=Nat.mul_le_mul_right a (show n≤n+(v.length+1) by omega)
    nlinarith only [z,t]

#print axioms grouped_pack
#print axioms grouped_weight
end FourthKernel.Moments

