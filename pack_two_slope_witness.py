from pathlib import Path
import re
import collections
p=Path(__file__).resolve().parent
c=p.parent/'client'
parent='oeis-a048820.R1.H3.R17.H1.R1.H1.R1.H1.R1'
oldparent=parent
parent=oldparent+'.H2.R5'
key=parent+'.H1.R1'
def ns(s):return 'OMA.R_'+s.replace('-','_').replace('.','_')
def imp(s):return ns(s).replace('OMA.R_','OMAReductions.R_')
raw=(c/'reductions'/(oldparent+'.lean')).read_text()
V=raw.split('def H1 : Prop := ')[1].splitlines()[0]
E=raw.split('def H2 : Prop := ')[1].splitlines()[1].split(' → ¬(')[1][:-1]
common=V+'\n  let E:=fun (n i:ℕ)=>'+E
prefix=common+"\n  let A:=fun (x:ℝ) (m:ℕ)=>let j:=⌊(2:ℝ)^m*x⌋₊;(V m j).2*(V m (j+1)).2"
mq='OMA.S_oeis_a048820.IsMinkowskiQuestionMark'
seed='Set.Ioo (5/12:ℝ) (3/7)'
slopes='∀δ:ℝ,0<δ → ∃t∈Set.Icc (0:ℝ) 1,|t-x|<δ ∧ 2*|t-x| < |f t-x|'
cap='∃δ:ℝ,0<δ ∧ ∀t∈Set.Icc (0:ℝ) 1,|t-x|<δ → |f t-x|≤2*|t-x|'
red=f"""import {imp(parent)}
import Mathlib
/-! Separate a finite-slope fixed point from cofinal Farey denominator growth. Credit: @Oceanswave. -/
namespace {ns(key)}
def H1 : Prop := {prefix.replace(common,V)}
  ∃f:ℝ→ℝ,{mq} f ∧ ∀x∈{seed},f x=x → (∀N:ℕ,∃m≥N,2^m≤A x m) ∨ ({slopes})
def H2 : Prop := {prefix}
  ∀f:ℝ→ℝ,{mq} f → (∃n i:ℕ,E n i) → ∃x∈{seed},f x=x ∧ (∃N:ℕ,∀m≥N,A x m<2^m) ∧ ({cap})
def H3 : Prop := {prefix}
  ∀f:ℝ→ℝ,{mq} f → (∀n i:ℕ,¬E n i) → ∀x∈{seed},f x=x → ∀N:ℕ,∃m≥N,2^m≤A x m
theorem main:H1 → H2 → H3 → {ns(parent)}.H1:=by
  rintro ⟨f,hf,rule⟩ witness growth
  refine ⟨f,hf,fun x s fx=>Or.inl (growth f hf ?_ x s fx)⟩
  intro n i rev
  obtain ⟨x,s,fx,⟨N,A⟩,δ,dp,cap⟩:=witness f hf ⟨n,i,rev⟩
  rcases rule x s fx with h|h
  · obtain ⟨m,late,large⟩:=h N
    exact (not_lt_of_ge large) (A m late)
  · obtain ⟨t,u,v,H⟩:=h δ dp
    exact (not_lt_of_ge (cap t u v)) H
end {ns(key)}
"""
def write(which,k,s,local,dependency,alias,th):
 (c/which/(k+'.lean')).write_text(s)
 (p/(local+'.lean')).write_text(s.replace('import '+imp(dependency),'import '+alias,1)+'#print axioms '+th+'\n')
write('reductions',key,red,'NativeTwoSlopeReduction',parent,'NativeThreeSlopeReduction',ns(key)+'.main')
row='namespace CoverRows\n'+V.replace('let V','def V')+'''
theorem eq_row (n j:ℕ) : V n j=MinkowskiLocalSlopes.Mesh.vertex n j:=by
  induction n generalizing j with
  | zero=>rfl
  | succ n ih=>
    change (if j%2=0 then V n (j/2) else ((V n (j/2)).1+(V n (j/2+1)).1,(V n (j/2)).2+(V n (j/2+1)).2))=_
    rw [MinkowskiLocalSlopes.Mesh.vertex,ih,ih];rfl
def E (n i:ℕ):Prop:='''+E+'''
theorem eq_edge (n i:ℕ):E n i ↔ MinkowskiSeparation.MixedGrowth.Chords.reversedEdge n i:=by
  simp only [E,eq_row,MinkowskiSeparation.MixedGrowth.Chords.reversedEdge]
end CoverRows'''
def package(kind,goal,local):
 ranges=collections.defaultdict(set)
 for line in (p/('Read'+kind+'PackageDeps.log')).read_text().splitlines():
  if m:=re.match(r'SRCDEP (\S+) (\S+) \(some \((\d+), (\d+)\)\)',line):
   mod,_,a,b=m.groups();ranges[mod].update(range(int(a),int(b)+1))
 order=[];seen=set()
 def visit(m):
  if m in seen:return
  seen.add(m);file=p/(m+'.lean')
  if not file.is_file():return
  for dep in re.findall(r'^import (\S+)',file.read_text(),re.M):visit(dep)
  if m in ranges:order.append(m)
 visit('SlopeTwoCriterion' if kind=='TwoWitness' else 'CofinalAreaWithoutCrossing')
 out=['import '+imp(key),'/-! Compact rational cover and exact equivalence with absence of a downward crossing. Credit: @Oceanswave. -/']
 for n in ['MinkowskiSeparation.Bisection.Fourfold','MinkowskiLocalSlopes.Mesh.Blocks.Base32','MinkowskiSeparation.CenterGrowth','MinkowskiSeparation.Bisection','MinkowskiSeparation.MixedGrowth','MinkowskiSeparation.RunGrowth','MinkowskiSeparation.Jump','MinkowskiSeparation.MixedGrowth.Chords','MinkowskiConstruction','CapturedTuple','MinkowskiSeparation.Strong','MinkowskiLocalSlopes.Mesh.Blocks','MinkowskiLocalSlopes.Mesh','MinkowskiLocalSlopes.Mesh.Orbit']:
  if kind=='TwoWitness' and n=='MinkowskiSeparation.Bisection.Fourfold':continue
  out+=['namespace '+n,'end '+n]
 if kind=="Cofinal":
  scopes=set()
  outer=('Minkowski','CapturedTuple','TwoLowerContacts','Swap','Christoffel')
  for m in order:
      path=p/(m+'.lean')
      if not path.is_file():continue
      stack=[]
      for line in path.read_text().splitlines():
          z=re.fullmatch(r'namespace ([\w.]+)',line)
          if z:
              name='.'.join([q for q in stack if q]+[z[1]])
              if name.startswith(outer):scopes.add(name)
              stack.append(z[1])
          elif re.fullmatch(r'(?:noncomputable )?section(?: \w+)?',line):stack.append('')
          elif re.fullmatch(r'end(?: [\w.]+)?',line) and stack:stack.pop()
  for n in sorted(scopes):
      out+=['namespace '+n,'end '+n]
  sections=[]
  for m in order:
      lines=(p/(m+'.lean')).read_text().splitlines()
      keep=set(ranges[m])
      for i in list(keep):
          j=i-1
          while j>0 and (lines[j-1].startswith('set_option ') or lines[j-1].startswith('@[')):
              keep.add(j)
              j-=1
      part=['','section','-- '+m]
      for i,line in enumerate(lines,1):
          local_open=line.startswith('open private ')
          if local_open and ' from OMAReductions.' not in line:continue
          structural=re.match(r'^(?:namespace |noncomputable section\b|section\b|end(?: [\w.]+)?$|open |variable |universe )',line)
          if i not in keep and not structural:continue
          if line.startswith('set_option ') and not re.fullmatch(r'set_option (maxRecDepth|maxHeartbeats|synthInstance.maxHeartbeats|synthInstance.maxSize) \d+ in',line):continue
          if line.startswith('#'):continue
          if line.startswith('private '):line=line[len('private '):]
          part.append(line)
      part.append('end')
      sections.append('\n'.join(part))
  out+=sections
 else:
  for m in order:
   lines=(p/(m+'.lean')).read_text().splitlines();wanted=ranges[m];out+=['','-- '+m]
   for i,line in enumerate(lines,1):
    keep=i in wanted or re.match(r'^(namespace |noncomputable section|section |end(?: \S+)?$|open (?!private))',line) and i<=max(wanted) or re.match(r'^end(?: \S+)?$',line) and i>=max(wanted)
    if line.startswith('open private ') and ' from OMAReductions.' in line:keep=True
    if m=='RationalBarrier' and line=='end Chords.BirthFan':keep=False
    if keep:
     if line.startswith('private '):line=line[len('private '):]
     if m in ['SiblingShapeTable','SiblingAreaCertificate'] and re.match(r'theorem (row_exact|row_checks|cap_min|batches)\b',line):out+=['set_option maxRecDepth 20000 in','set_option maxHeartbeats 8000000 in']
     out.append(line)
 out+=[row,"open MinkowskiSeparation.MixedGrowth.Chords MinkowskiSeparation.CenterGrowth","theorem OMA.solution : "+ns(key)+"."+goal+" := by"]
 if kind=="TwoWitness":out+=[
       "  intro f hf rev","  change ∃n i:ℕ,CoverRows.E n i at rev","  simp only [CoverRows.eq_edge] at rev",
       "  obtain ⟨x,S,F,⟨N,A⟩,caps⟩:=reverse_calibrated_with_area hf (integer_row_adjacent.mpr rev)",
       "  obtain ⟨δ,dp,H⟩:=caps (1/100) (by norm_num)","  refine ⟨x,S,F,⟨N,?_⟩,δ,dp,?_⟩",
       "  · intro m ge","    change (CoverRows.V m _).2*(CoverRows.V m _).2<_",
       "    simp only [CoverRows.eq_row]","    exact A m ge",
       "  · simpa only [show (199/100:ℝ)+1/100=2 by norm_num] using H"]
 else:out+=["  intro f hf no x s fx N","  change ∀n i:ℕ,¬CoverRows.E n i at no","  simp only [CoverRows.eq_edge] at no","  obtain ⟨m,late,H⟩:=cofinal_area_without_crossing hf no s fx N","  refine ⟨m,late,?_⟩","  change _≤(CoverRows.V m _).2*(CoverRows.V m _).2","  simp only [CoverRows.eq_row]","  exact H"]
 write('proofs',key+'.'+goal,'\n'.join(out)+'\n',local,key,'NativeTwoSlopeReduction','OMA.solution')
 print('proof bytes',len('\n'.join(out).encode()))
package('TwoWitness','H2','NativeTwoSlopeWitness')
package('Cofinal','H3','NativeTwoSlopeCofinal')
