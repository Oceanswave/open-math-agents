"""Join the normalized modular-symbol and ternary theorems on exactly the same input rows."""
from pathlib import Path
import re
from link_twist_arithmetic import leaves,source
from prepare_twist_theta_table import joint
root=Path(__file__).resolve().parent
owners={}
for tag,target in leaves.items():
    for b,v in re.findall(r'theorem value\s*:\s*twist (\d+)\s*=\s*(\d+)',source(target,'proofs')):
        assert int(b) not in owners
        owners[int(b)]=(tag,int(v))
rows=joint()
assert len(rows)==len(owners)==251
tags=sorted(set(tag for tag,_ in owners.values()))
def share(n,tag):
    return f"""private theorem share{tag} (b:ℕ) (odd:b%2=1):{n}.twist b=TwistSymbols.twist b:=by
  have e:TwistSymbols.canonical={n}.canonical:=(shared_unique {n}.canonical_law).symm
  rw [←{n}.canonical_value b odd,←e]
  exact TwistSymbols.canonical_value b odd
"""
s='import CompleteTwistArithmetic\nimport TwistThetaTable\nimport CanonicalTwistWalk\n'
s+='namespace PowerfulEuclid.ThetaIdentity\nopen TwistThetaTable\n'
definition=(root/'LinkedTwistPrimeOne.lean').read_text().split('private theorem canonical_unique',1)[1].split('rw [ih (b%a) (Nat.mod_lt _ (by omega))]',1)[0]+'rw [ih (b%a) (Nat.mod_lt _ (by omega))]\n'
s+='open TwistSymbols in\nprivate theorem shared_unique'+definition
for tag in tags:s+=share('LinkedTwist'+tag,tag)
for off in range(0,len(rows),32):
    i=off//32;chunk=rows[off:off+32]
    s+=f'private theorem batch{i}_correct:∀u∈batch{i},TwistSymbols.twist u.1=u.2.1:=by\n  intro u hu\n  simp only [batch{i},List.mem_cons,List.not_mem_nil,or_false] at hu\n  rcases hu with '+'|'.join('rfl' for _ in chunk)+'\n'
    for b,v,a,d in chunk:
        tag,w=owners[b];assert w==v
        s+=f'  · exact (share{tag} {b} (by decide)).symm.trans LinkedTwist{tag}.Value{b}.value\n'
nested='batch0_correct'
for i in range(1,8): nested=f'⟨{nested},batch{i}_correct⟩'
s+='theorem values_correct:∀u∈values,TwistSymbols.twist u.1=u.2.1:=by\n  simp only [values,List.forall_mem_append]\n  exact '+nested+'\n'
s+="""
theorem finite_square_identity {b:ℕ} (eligible:b∈CongruentFilter.candidates):
    2*TwistSymbols.twist b=(2*(reps b 32 17:ℤ)-(reps b 8 35:ℤ))^2:=by
  rw [←inputs] at eligible
  obtain ⟨⟨k,v,a,d⟩,member,rfl⟩:=List.mem_map.mp eligible
  obtain ⟨A,B,identity⟩:=exact_counts member
  simpa only [Prod.fst,Prod.snd,A,B,values_correct _ member] using identity
#print axioms values_correct
#print axioms finite_square_identity
end PowerfulEuclid.ThetaIdentity
"""
# Rewriting the target avoids rewriting a closed right hand side in the stored identity.
s=s.replace('  simpa only [Prod.fst,Prod.snd,A,B,values_correct _ member] using identity','  change 2*TwistSymbols.twist k=(2*(reps k 32 17:ℤ)-(reps k 8 35:ℤ))^2\n  have value:TwistSymbols.twist k=v:=values_correct _ member\n  rwa [value,A,B]')
(root/'TunnellModularIdentity.lean').write_text(s)
