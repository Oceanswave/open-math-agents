import RunStartVariation
import AllExceptionCardinality
namespace FourthKernel.RunStatistics
open FourthKernel.Tail Finset OMA.S_oeis_a121571
noncomputable section
open scoped Classical

def endValues:Finset ℕ:=allExceptionValues.filter fun n=>n+1∉allExceptionValues
def consecutivePairs:Finset ℕ:=allExceptionValues.filter fun n=>n+1∈allExceptionValues
def pairTops:Finset ℕ:=allExceptionValues.filter fun n=>n-1∈allExceptionValues

theorem consecutive_spec (n:ℕ):n∈consecutivePairs ↔ ¬Rep n ∧ ¬Rep (n+1):=by
  simp only [consecutivePairs,mem_filter,mem_all_exception]

theorem end_spec (n:ℕ):n∈endValues ↔ ¬Rep n ∧ Rep (n+1):=by
  simp only [endValues,mem_filter,mem_all_exception,not_not]

theorem consecutive_shift:consecutivePairs.image (·+1)=pairTops:=by
  ext n
  constructor
  · rintro mem
    obtain ⟨x,h,rfl⟩:=mem_image.mp mem
    obtain ⟨lo,hi⟩:=mem_filter.mp h
    exact mem_filter.mpr ⟨hi,by simpa using lo⟩
  · intro h
    obtain ⟨mem,prior⟩:=mem_filter.mp h
    have pos:0<n:=Nat.pos_of_ne_zero (fun e=>(mem_all_exception n).mp mem (e ▸ zero_represented))
    have eq:n-1+1=n:=by omega
    exact mem_image.mpr ⟨n-1,mem_filter.mpr ⟨prior,eq ▸ mem⟩,eq⟩

private theorem finite_boundaries (S:Finset ℕ) (zero:0∉S):
    let startValues:=S.filter (fun n=>n-1∉S)
    let endValues:=S.filter (fun n=>n+1∉S)
    let consecutivePairs:=S.filter (fun n=>n+1∈S)
    endValues.card=startValues.card ∧ consecutivePairs.card+startValues.card=S.card ∧
      (∑n∈endValues,n)=(∑n∈startValues,n)+consecutivePairs.card:=by
  let startValues:=S.filter (fun n=>n-1∉S)
  let endValues:=S.filter (fun n=>n+1∉S)
  let consecutivePairs:=S.filter (fun n=>n+1∈S)
  let pairTops:=S.filter (fun n=>n-1∈S)
  change endValues.card=startValues.card ∧ consecutivePairs.card+startValues.card=S.card ∧ (∑n∈endValues,n)=(∑n∈startValues,n)+consecutivePairs.card
  have move:consecutivePairs.image (·+1)=pairTops:=by
    ext n
    constructor
    · intro h
      obtain ⟨x,m,rfl⟩:=mem_image.mp h
      obtain ⟨l,r⟩:=mem_filter.mp m
      exact mem_filter.mpr ⟨r,by simpa using l⟩
    · intro h
      obtain ⟨m,prior⟩:=mem_filter.mp h
      have pos:0<n:=Nat.pos_of_ne_zero (fun e=>zero (e ▸ m))
      have eq:n-1+1=n:=by omega
      exact mem_image.mpr ⟨n-1,mem_filter.mpr ⟨prior,eq ▸ m⟩,eq⟩
  have bij:consecutivePairs.card=pairTops.card:=by
    rw [←move,card_image_of_injOn (fun a _ b _ eq=>by omega)]
  have front:pairTops.card+startValues.card=S.card:=
    Finset.card_filter_add_card_filter_not (s:=S) (fun n=>n-1∈S)
  have back:consecutivePairs.card+endValues.card=S.card:=
    Finset.card_filter_add_card_filter_not (s:=S) (fun n=>n+1∈S)
  have F:(∑n∈pairTops,n)+(∑n∈startValues,n)=∑n∈S,n:=
    sum_filter_add_sum_filter_not S (fun n=>n-1∈S) id
  have B:(∑n∈consecutivePairs,n)+(∑n∈endValues,n)=∑n∈S,n:=
    sum_filter_add_sum_filter_not S (fun n=>n+1∈S) id
  have shift:(∑n∈pairTops,n)=(∑n∈consecutivePairs,n)+consecutivePairs.card:=by
    rw [←move,sum_image (fun a _ b _ eq=>by omega),sum_add_distrib]
    simp
  omega
private theorem positive_exception (n:ℕ) (h:n∈allExceptionValues):0<n:=
  Nat.pos_of_ne_zero (fun e=>(mem_all_exception n).mp h (e ▸ zero_represented))

private theorem zero_absent:0∉allExceptionValues:=fun m=>(positive_exception 0 m).false

private theorem boundary_congr (S E B P:Finset ℕ)
    (zero:0∉S) (e:E=S.filter (fun n=>n+1∉S)) (b:B=S.filter (fun n=>n-1∉S)) (p:P=S.filter (fun n=>n+1∈S)):
    E.card=B.card ∧ P.card+B.card=S.card ∧ (∑n∈E,n)=(∑n∈B,n)+P.card:=by
  subst E;subst B;subst P;exact finite_boundaries S zero

theorem boundary_identity:
    endValues.card=startValues.card ∧ consecutivePairs.card+startValues.card=allExceptionValues.card ∧
    (∑n∈endValues,n)=(∑n∈startValues,n)+consecutivePairs.card:=
  boundary_congr allExceptionValues endValues startValues consecutivePairs zero_absent
    (Finset.ext fun n=>by simp only [endValues,mem_filter])
    (Finset.ext fun n=>by simp only [startValues,mem_filter])
    (Finset.ext fun n=>by simp only [consecutivePairs,mem_filter])

theorem pair_population:consecutivePairs.card+startValues.card=31332338304:=
  Eq.trans (a:=consecutivePairs.card+startValues.card) (b:=allExceptionValues.card) (c:=31332338304)
    boundary_identity.2.1 all_exception_population

#print axioms consecutive_spec
#print axioms end_spec
#print axioms consecutive_shift
#print axioms boundary_identity
#print axioms pair_population
end
end FourthKernel.RunStatistics

