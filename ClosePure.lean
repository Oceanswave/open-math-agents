import PureCase52
import PureCase53
import PureCase54
import PureCase55
import PureCase56
import PureCase57
import PureCase58
import PureCase59
import PureCase60
import PureCase61
import PureCase62
import PureCase63
import PureCase64
import PureReduction
namespace FourthKernel.Pure1
open PrimeFourthCover Finset
private theorem scalar (r : ℕ)
    [d : DecidablePred (fun q : ℕ => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))] :
    (@Finset.filter ℕ (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))
      d (Finset.range (340250525752/240+1))).card=missed r := by
  unfold missed
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

private theorem grouped (f : ℕ → ℕ)
    (n68 : f 68=251099285)
    (n213 : f 213=251099287)
    (n69 : f 69=276969953)
    (n214 : f 214=276969955)
    (n70 : f 70=305203331)
    (n215 : f 215=305203333)
    (n71 : f 71=335963157)
    (n216 : f 216=335963159)
    (n72 : f 72=369427225)
    (n217 : f 217=369427227)
    : (∑ i∈range 5, (f (68+i)+f (213+i)))=3077325912 := by
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceAdd,n68,n213,n69,n214,n70,n215,n71,n216,n72,n217]
open scoped Classical in
theorem piece : OMA.R_oeis_a121571_R1_H3_R1_H2_R1.H1 := by
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  have eq (r : ℕ) : f r=missed r := @scalar r _
  change (∑ i∈range 5, (f (68+i)+f (213+i)))=3077325912
  exact grouped f
    ((eq 68).trans Pure52.count68) ((eq 213).trans Pure52.count213)
    ((eq 69).trans Pure53.count69) ((eq 214).trans Pure53.count214)
    ((eq 70).trans Pure54.count70) ((eq 215).trans Pure54.count215)
    ((eq 71).trans Pure55.count71) ((eq 216).trans Pure55.count216)
    ((eq 72).trans Pure56.count72) ((eq 217).trans Pure56.count217)
end FourthKernel.Pure1
namespace FourthKernel.Pure2
open PrimeFourthCover Finset
private theorem scalar (r : ℕ)
    [d : DecidablePred (fun q : ℕ => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))] :
    (@Finset.filter ℕ (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))
      d (Finset.range (340250525752/240+1))).card=missed r := by
  unfold missed
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

private theorem grouped (f : ℕ → ℕ)
    (n73 : f 73=405774535)
    (n218 : f 218=405774537)
    (n74 : f 74=445189329)
    (n219 : f 219=445189331)
    (n75 : f 75=487818523)
    (n220 : f 220=487818525)
    (n76 : f 76=533815160)
    (n221 : f 221=533815162)
    : (∑ i∈range 4, (f (73+i)+f (218+i)))=3745195102 := by
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceAdd,n73,n218,n74,n219,n75,n220,n76,n221]
open scoped Classical in
theorem piece : OMA.R_oeis_a121571_R1_H3_R1_H2_R1.H2 := by
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  have eq (r : ℕ) : f r=missed r := @scalar r _
  change (∑ i∈range 4, (f (73+i)+f (218+i)))=3745195102
  exact grouped f
    ((eq 73).trans Pure57.count73) ((eq 218).trans Pure57.count218)
    ((eq 74).trans Pure58.count74) ((eq 219).trans Pure58.count219)
    ((eq 75).trans Pure59.count75) ((eq 220).trans Pure59.count220)
    ((eq 76).trans Pure60.count76) ((eq 221).trans Pure60.count221)
end FourthKernel.Pure2
namespace FourthKernel.Pure3
open PrimeFourthCover Finset
private theorem scalar (r : ℕ)
    [d : DecidablePred (fun q : ℕ => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))] :
    (@Finset.filter ℕ (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))
      d (Finset.range (340250525752/240+1))).card=missed r := by
  unfold missed
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

private theorem grouped (f : ℕ → ℕ)
    (n77 : f 77=583362572)
    (n222 : f 222=583362574)
    (n78 : f 78=636636358)
    (n223 : f 223=636636360)
    : (∑ i∈range 2, (f (77+i)+f (222+i)))=2439997864 := by
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceAdd,n77,n222,n78,n223]
open scoped Classical in
theorem piece : OMA.R_oeis_a121571_R1_H3_R1_H2_R1.H3 := by
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  have eq (r : ℕ) : f r=missed r := @scalar r _
  change (∑ i∈range 2, (f (77+i)+f (222+i)))=2439997864
  exact grouped f
    ((eq 77).trans Pure61.count77) ((eq 222).trans Pure61.count222)
    ((eq 78).trans Pure62.count78) ((eq 223).trans Pure62.count223)
end FourthKernel.Pure3
namespace FourthKernel.Pure4
open PrimeFourthCover Finset
private theorem scalar (r : ℕ)
    [d : DecidablePred (fun q : ℕ => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))] :
    (@Finset.filter ℕ (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))
      d (Finset.range (340250525752/240+1))).card=missed r := by
  unfold missed
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

private theorem grouped (f : ℕ → ℕ)
    (n79 : f 79=693809638)
    (n224 : f 224=693809640)
    (n80 : f 80=755107796)
    (n225 : f 225=755107798)
    : (∑ i∈range 2, (f (79+i)+f (224+i)))=2897834872 := by
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceAdd,n79,n224,n80,n225]
open scoped Classical in
theorem piece : OMA.R_oeis_a121571_R1_H3_R1_H2_R1.H4 := by
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  have eq (r : ℕ) : f r=missed r := @scalar r _
  change (∑ i∈range 2, (f (79+i)+f (224+i)))=2897834872
  exact grouped f
    ((eq 79).trans Pure63.count79) ((eq 224).trans Pure63.count224)
    ((eq 80).trans Pure64.count80) ((eq 225).trans Pure64.count225)
end FourthKernel.Pure4
theorem FourthKernel.Pure : OMA.R_oeis_a121571_R1_H3_R1.H2 := OMA.R_oeis_a121571_R1_H3_R1_H2_R1.main FourthKernel.Pure1.piece FourthKernel.Pure2.piece FourthKernel.Pure3.piece FourthKernel.Pure4.piece
