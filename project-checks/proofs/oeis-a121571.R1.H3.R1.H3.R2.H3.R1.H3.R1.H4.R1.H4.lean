import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H4_R1
import Mathlib

/-! Certify a congruence class of quotient sums using prime subset sums and a sparse bitset recurrence. Credit: @Oceanswave. -/
namespace PrimeFourthRows
open Finset

/-- Each row represents one fixed number of primes, with bit i giving the quotient sum. -/
def rows (bound : ℕ) : List ℕ → ℕ → ℕ
  | [],k => if k=0 then 1 else 0
  | _::ws,0 => rows bound ws 0
  | w::ws,k+1 => rows bound ws (k+1) |||
      (((rows bound ws k) <<< (w^4/240)) &&& (2^(bound+1)-1))

theorem row_spec (bound : ℕ) (ps : List ℕ) (uniq : ps.Nodup) (k q : ℕ) (hq : q ≤ bound) :
    (rows bound ps k).testBit q = true ↔
    ∃ T ⊆ ps.toFinset, T.card = k ∧ ∑ p ∈ T, p^4/240 = q := by
  classical
  induction ps generalizing k q with
  | nil =>
    cases k <;> simp [rows,Nat.testBit_one_eq_true_iff_self_eq_zero] <;> omega
  | cons p ps ih =>
    have hp : p ∉ ps.toFinset := by simpa using (List.nodup_cons.mp uniq).1
    have tail := (List.nodup_cons.mp uniq).2
    rw [List.toFinset_cons]
    cases k with
    | zero =>
      rw [rows,ih tail 0 q hq]
      simp
    | succ k =>
      rw [rows,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_one, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true]
      simp only [decide_eq_true_eq, Nat.lt_succ_iff, hq, and_true]
      constructor
      · rintro (skip|⟨hw,hit⟩)
        · obtain ⟨T,sub,card,total⟩ := (ih tail (k+1) q hq).mp skip
          exact ⟨T,sub.trans (subset_insert p _),card,total⟩
        · obtain ⟨T,sub,card,total⟩ := (ih tail k (q-p^4/240) (by omega)).mp hit
          have fresh : p∉T := fun h => hp (sub h)
          refine ⟨insert p T,insert_subset_insert _ sub,by simp [fresh,card],?_⟩
          rw [sum_insert fresh,total];omega
      · rintro ⟨T,sub,card,total⟩
        by_cases used : p∈T
        · right
          have sub' : T.erase p ⊆ ps.toFinset := by
            intro t ht
            exact (mem_insert.mp (sub (mem_of_mem_erase ht))).resolve_left (ne_of_mem_erase ht)
          have part := sum_erase_add T (fun w : ℕ => w^4/240) used
          change (∑ w ∈ T.erase p, w^4/240) + p^4/240 = ∑ w ∈ T, w^4/240 at part
          rw [total] at part
          exact ⟨by omega,(ih tail k (q-p^4/240) (by omega)).mpr
            ⟨T.erase p,sub',by rw [card_erase_of_mem used,card];omega,by omega⟩⟩
        · left
          exact (ih tail (k+1) q hq).mpr ⟨T,fun i hi =>
            (mem_insert.mp (sub hi)).resolve_left (fun eq => used (eq ▸ hi)),card,total⟩

theorem prime_quotient {p : ℕ} (hp : p.Prime) (small : 7≤p) (large : p≤763) :
    p^4 = 240*(p^4/240)+1 := by
  have tab : ∀ j : Fin 764, j.val.Prime → 7≤j.val → j.val^4%240=1 := by decide +kernel
  have mod := tab ⟨p,by omega⟩ hp small
  change p^4%240=1 at mod
  omega

def early : Finset ℕ := {2,3,5}
def primes : List ℕ := (((Icc 7 763).filter Nat.Prime).sort (·≤·))

private theorem prime_limit {s : Finset ℕ} {m p : ℕ} (total : m=∑ i ∈ s,i^4)
    (bound : m≤340250525752) (mem : p∈s) : p≤763 := by
  have small : p^4≤∑ i ∈ s,i^4 := single_le_sum (fun (i : ℕ) _ => Nat.zero_le (i^4)) mem
  by_contra! bad
  have big := Nat.pow_le_pow_left (show 764≤p by omega) 4
  norm_num at big
  omega

private theorem base_eq {s : Finset ℕ} (h : s⊆primes.toFinset) :
    ∑ p ∈ s,p^4 = 240*(∑ p ∈ s,p^4/240)+s.card := by
  have each (p : ℕ) (hp : p∈s) : p^4=240*(p^4/240)+1 := by
    have hm := h hp
    simp [primes] at hm
    exact prime_quotient hm.2 hm.1.1 hm.1.2
  rw [sum_congr rfl each,sum_add_distrib,←mul_sum]
  simp

/-- The first 76 eligible primes already exceed the global budget.
Comparison uses the total deficit from 401^4 on primes below 401. -/
theorem card_cap {T : Finset ℕ} (pr : ∀ p ∈ T, 7≤p ∧ p.Prime)
    (total : ∑ p ∈ T,p^4 ≤ 340250525752) : T.card ≤ 75 := by
  classical
  let low := (Finset.Icc 7 401).filter Nat.Prime
  have subset : T.filter (· ≤ 401) ⊆ low := by
    intro i hi
    obtain ⟨hi,le⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(pr i hi).1,le⟩,(pr i hi).2⟩
  have deficit : ∑ p ∈ T, (401^4 - p^4) ≤ ∑ p ∈ low, (401^4-p^4) := by
    rw [← Finset.sum_filter_add_sum_filter_not T (·≤401) (fun p : ℕ => 401^4-p^4)]
    have z : ∑ p ∈ T.filter (fun a => ¬a≤401), (401^4-p^4)=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := (mem_filter.mp hi).2
      have bound : 401 ≤ i := by omega
      exact Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left bound 4)
    rw [z,add_zero]
    exact sum_le_sum_of_subset subset
  have val : ∑ p ∈ low, (401^4-p^4) = 1604296996800 := by decide +kernel
  have offset : T.card * 401^4 ≤ (∑ p ∈ T,p^4) + (∑ p ∈ T,(401^4-p^4)) := by
    rw [← sum_add_distrib, ← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun i hi => by omega)
  omega


theorem rep_iff_rows {m : ℕ} (bound : m≤340250525752) :
    OMA.S_oeis_a121571.Rep m ↔
    ∃ E ⊆ early, ∃ k q : ℕ, k≤75 ∧ q≤340250525752/240 ∧
      (rows (340250525752/240) primes k).testBit q = true ∧
      m = (∑ p ∈ E,p^4)+240*q+k := by
  classical
  have nd : primes.Nodup := Finset.sort_nodup _ _
  constructor
  · rintro ⟨s,good,total⟩
    let E := s ∩ early
    let T := s \ early
    have hE : E ⊆ early := inter_subset_right
    have hT : T ⊆ primes.toFinset := by
      intro p hp
      obtain ⟨ms,ne⟩ := mem_sdiff.mp hp
      have pp := good p ms
      have hi := prime_limit total bound ms
      have lo : 7≤p := by
        by_contra! lt
        have cases : ∀ i : Fin 7, i.val.Prime → i.val∈early := by decide
        exact ne (cases ⟨p,lt⟩ pp)
      simpa [primes] using (show (7≤p ∧ p≤763) ∧ p.Prime from ⟨⟨lo,hi⟩,pp⟩)
    have pieces : E ∪ T = s := by ext p; simp [E,T];tauto
    have apart : Disjoint E T := disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 (mem_inter.mp a).2)
    have all : m=(∑ p ∈ E,p^4)+240*(∑ p ∈ T,p^4/240)+T.card := by
      calc
        m = ∑ p ∈ E∪T,p^4 := pieces ▸ total
        _ = _ := by rw [sum_union apart,base_eq hT];omega
    have qle : (∑ p ∈ T,p^4/240) ≤ 340250525752/240 := by omega
    have tk : T.card ≤ 75 := by
      apply card_cap
      · intro p hp
        have mem := hT hp
        simp [primes] at mem
        exact ⟨mem.1.1,mem.2⟩
      · rw [base_eq hT];omega
    exact ⟨E,hE,T.card,_,tk,qle,(row_spec _ _ nd _ _ qle).mpr ⟨T,hT,rfl,rfl⟩,all⟩
  · rintro ⟨E,hE,k,q,_,qle,bits,total⟩
    obtain ⟨T,hT,hk,hq⟩ := (row_spec _ _ nd _ _ qle).mp bits
    have inT {p : ℕ} (hp : p∈T) : (7≤p ∧ p≤763) ∧ p.Prime := by
      simpa [primes] using hT hp
    have inE {p : ℕ} (hp : p∈E) : p=2 ∨ p=3 ∨ p=5 := by simpa [early] using hE hp
    have apart : Disjoint E T := disjoint_left.mpr fun p he ht => by
      have lo := (inT ht).1.1
      rcases inE he with rfl|rfl|rfl <;> omega
    refine ⟨E∪T,?_,?_⟩
    · intro p hp
      rcases mem_union.mp hp with he|ht
      · rcases inE he with rfl|rfl|rfl <;> decide
      · exact (inT ht).2
    · rw [sum_union apart,base_eq hT,hk,hq,total];omega


theorem special_rows (r q : ℕ) (hr : 145≤r ∧ r≤152)
    (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔
      (rows (340250525752/240) primes (r-97)).testBit q=true ∨
      (rows (340250525752/240) primes (r-81)).testBit q=true ∨
      (2≤q ∧ (rows (340250525752/240) primes (r-145)).testBit (q-2)=true) := by
  let offsets : Finset ℕ := {0,16,81,97,625,641,706,722}
  have off : early.powerset.image (fun E => ∑ p ∈ E,p^4) = offsets := by decide +kernel
  have realize {e : ℕ} (he : e∈offsets) : ∃ E⊆early, ∑ p ∈ E,p^4=e := by
    rw [← off,mem_image] at he
    obtain ⟨E,mem,eq⟩ := he
    exact ⟨E,mem_powerset.mp mem,eq⟩
  rw [rep_iff_rows lim]
  constructor
  · rintro ⟨E,hE,k,u,cap,ub,bit,h⟩
    have m : (∑ p ∈ E,p^4)∈offsets := off ▸ mem_image_of_mem _ (mem_powerset.mpr hE)
    simp only [offsets,mem_insert,mem_singleton] at m
    rcases m with h0|h16|h81|h97|h625|h641|h706|h722
    · exfalso; omega
    · exfalso; omega
    · have uq : u=q := by omega
      have kr : k=r-81 := by omega
      rw [kr,uq] at bit
      exact Or.inr (Or.inl bit)
    · have uq : u=q := by omega
      have kr : k=r-97 := by omega
      rw [kr,uq] at bit
      exact Or.inl bit
    · have uq : u+2=q := by omega
      have kr : k=r-145 := by omega
      have uq' : u=q-2 := by omega
      rw [kr,uq'] at bit
      exact Or.inr (Or.inr ⟨by omega,bit⟩)
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · have mk (e k u : ℕ) (he : e∈offsets) (cap : k≤75)
        (bit : (rows (340250525752/240) primes k).testBit u=true)
        (eq : 240*q+r=e+240*u+k) :
        ∃ E ⊆ early, ∃ k u : ℕ, k≤75 ∧ u≤340250525752/240 ∧
        (rows (340250525752/240) primes k).testBit u=true ∧ 240*q+r=(∑ p ∈ E,p^4)+240*u+k := by
      obtain ⟨E,hE,es⟩ := realize he
      exact (show ∃ E ⊆ early, ∃ k u : ℕ, k≤75 ∧ u≤340250525752/240 ∧
        (rows (340250525752/240) primes k).testBit u=true ∧ 240*q+r=(∑ p ∈ E,p^4)+240*u+k
        from ⟨E,hE,k,u,cap,by omega,bit,by omega⟩)
    rintro (h|h|⟨hq,h⟩)
    · exact mk 97 _ _ (by decide) (by omega) h (by omega)
    · exact mk 81 _ _ (by decide) (by omega) h (by omega)
    · exact mk 625 _ _ (by decide) (by omega) h (by omega)

end PrimeFourthRows

namespace PrimeFourthChunks

def segment (w x j : ℕ) := (x >>> (j*w)) &&& (2^w-1)

theorem segment_bit {w x j i : ℕ} : (segment w x j).testBit i =
    (decide (i<w) && x.testBit (j*w+i)) := by
  simp only [segment,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
  rw [Bool.and_comm]

def shiftInto (w d j : ℕ) (old : ℕ → ℕ) : ℕ :=
  if j < d/w then 0 else
    (((old (j-d/w)) <<< (d%w)) &&& (2^w-1)) |||
    (if d/w<j then ((old (j-d/w-1)) &&& (2^w-1)) >>> (w-d%w) else 0)

/-- Read at most two source words to construct a word of a shifted bitset. -/
theorem shiftInto_correct (w d x j : ℕ) (hw : 0<w) :
    shiftInto w d j (segment w x) = segment w (x <<< d) j := by
  have div := Nat.div_add_mod d w
  have rem := Nat.mod_lt d hw
  rw [mul_comm w] at div
  apply Nat.eq_of_testBit_eq
  intro i
  rw [segment_bit,Nat.testBit_shiftLeft]
  by_cases before : j<d/w
  · have skip : j*w+w ≤ (d/w)*w := by
      rw [← Nat.succ_mul];exact Nat.mul_le_mul_right w before
    simp only [shiftInto,if_pos before,Nat.zero_testBit]
    by_cases fit : i<w <;> simp [fit,show i<w → ¬d ≤ j*w+i by omega]
  · let z:=j-d/w
    have pos : d/w ≤ j := by omega
    have ji : j=z+d/w := by dsimp [z];omega
    have coord : j*w=z*w+(d/w)*w := by conv_lhs => rw [ji,Nat.add_mul]
    have width : w-d%w+d%w=w := by omega
    simp only [shiftInto,if_neg before,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft]
    rw [Nat.testBit_two_pow_sub_one,segment_bit]
    by_cases prev : d/w<j
    · rw [if_pos prev,Nat.testBit_shiftRight,Nat.testBit_and,segment_bit,Nat.testBit_two_pow_sub_one]
      have succ : z=z-1+1 := by dsimp [z];omega
      have prevcoord : z*w=(z-1)*w+w := by conv_lhs => rw [succ,Nat.add_mul,one_mul]
      by_cases fit : i<w
      · by_cases carry : d%w ≤ i
        · have idx : (j-d/w)*w+(i-d%w)=j*w+i-d := by change z*w+_= _;omega
          have right : ¬w-d%w+i<w := by omega
          have left : i-d%w<w := by omega
          have valid : d ≤ j*w+i := by omega
          simp [carry,fit,right,left,valid,idx]
        · have idx : (j-d/w-1)*w+(w-d%w+i)=j*w+i-d := by change (z-1)*w+_= _;omega
          have right : w-d%w+i<w := by omega
          have valid : d ≤ j*w+i := by omega
          simp [carry,fit,right,valid,idx]
      · have right : ¬w-d%w+i<w := by omega
        simp [fit,right]
    · have same : j=d/w := by omega
      have zero : j-d/w=0 := by omega
      have coord0 : j*w=(d/w)*w := by rw [same]
      rw [if_neg prev,Nat.zero_testBit]
      by_cases fit : i<w
      · by_cases carry : d%w ≤ i
        · have idx : i-d%w=j*w+i-d := by omega
          have left : i-d%w<w := by omega
          have valid : d ≤ j*w+i := by omega
          simp [fit,carry,zero,idx,valid,show j*w+i-d<w by omega]
        · have invalid : ¬d ≤ j*w+i := by omega
          simp [fit,carry,invalid]
      · simp [fit]


private theorem segment_or (w x y j : ℕ) :
    segment w (x ||| y) j = segment w x j ||| segment w y j := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [segment_bit,Nat.testBit_or,Nat.testBit_or,segment_bit,segment_bit]
  cases decide (t<w) <;> simp

def whole : List ℕ → ℕ → ℕ
  | [],k => if k=0 then 1 else 0
  | _::ds,0 => whole ds 0
  | d::ds,k+1 => whole ds (k+1) ||| (whole ds k <<< d)

def chunk (w : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [],k,j => segment w (if k=0 then 1 else 0) j
  | _::ds,0,j => chunk w ds 0 j
  | d::ds,k+1,j => chunk w ds (k+1) j ||| shiftInto w d j (chunk w ds k)

theorem chunk_correct (w : ℕ) (hw : 0<w) (ds : List ℕ) (k j : ℕ) :
    chunk w ds k j=segment w (whole ds k) j := by
  induction ds generalizing k j with
  | nil => rfl
  | cons d ds ih =>
    cases k with
    | zero => exact ih _ _
    | succ k =>
      have fn : chunk w ds k=segment w (whole ds k) := funext (ih k)
      rw [chunk,whole,ih (k+1),fn,shiftInto_correct _ _ _ _ hw,segment_or]


end PrimeFourthChunks

namespace PrimeFourthFields

def pack (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | z::zs => base*pack base zs+z

theorem land_fields (w a b c d : ℕ) (bfit : b<2^w) (dfit : d<2^w) :
    (2^w*a+b) &&& (2^w*c+d) = 2^w*(a &&& c)+(b &&& d) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have bd : b &&& d < 2^w := (show b &&& d≤b from Nat.and_le_left).trans_lt bfit
  simp only [Nat.testBit_and,Nat.testBit_two_pow_mul_add _ bfit,
    Nat.testBit_two_pow_mul_add _ dfit,Nat.testBit_two_pow_mul_add _ bd]
  split <;> simp [Nat.testBit_and]

def stripe (w n : ℕ) : ℕ :=
  pack (2^(2*w)) (List.replicate n (2^w-1))

def combine (w n x : ℕ) : ℕ :=
  (x &&& stripe w n) + ((x &&& (2^w*stripe w n))/2^w)

/-- The masked addition can be performed on all fields of the packed natural
at once. Each output field contains the sum of its two original halves. -/
theorem combine_pairs (w : ℕ) (ps : List (ℕ×ℕ))
    (fit : ∀ p ∈ ps, p.1<2^w ∧ p.2<2^w) :
    combine w ps.length
      (pack (2^(2*w)) (ps.map (fun (a,b) => 2^w*b+a))) =
    pack (2^(2*w)) (ps.map fun (a,b) => a+b) := by
  induction ps with
  | nil => simp [combine,stripe,pack]
  | cons head ps ih =>
    obtain ⟨a,b⟩ := head
    obtain ⟨ha,hb⟩ := fit (a,b) (by simp)
    have tail : ∀ p ∈ ps, p.1<2^w ∧ p.2<2^w := fun p hp => fit p (by simp [hp])
    let A := 2^w
    let B := 2^(2*w)
    let old := pack B (ps.map fun (a,b) => A*b+a)
    let low := stripe w ps.length
    have sq : B=A*A := by dsimp [A,B];rw [two_mul,pow_add]
    have pos : 0<A := Nat.two_pow_pos w
    have bounded : A*b+a<B := by
      rw [sq]
      calc A*b+a < A*b+A := Nat.add_lt_add_left ha _
           _ = A*(b+1) := by ring
           _ ≤ A*A := Nat.mul_le_mul_left _ hb
    have lowFit : A-1 < B := by rw [sq]; exact (Nat.sub_lt pos (by decide)).trans_le (Nat.le_mul_self _)
    have highFit : A*(A-1)<B := by rw [sq];exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt pos (by decide)) pos
    have lsb : (A*b+a) &&& (A-1) = a := by
      dsimp [A];rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt ha]
    have msb : (A*b+a) &&& (A*(A-1))=A*b := by
      have cat := land_fields w b a (A-1) 0 ha pos
      simp only [Nat.add_zero,Nat.and_zero] at cat
      dsimp [A] at cat ⊢
      rw [cat,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hb]
    have out := ih tail
    change combine w ps.length old = _ at out
    change _=B*(pack B (ps.map fun (a,b) => a+b))+(a+b)
    rw [← out]
    change ((B*old+(A*b+a)) &&& (B*low+(A-1))) +
      (((B*old+(A*b+a)) &&& (A*(B*low+(A-1))))/A) =
      B*((old &&& low)+(old &&& (A*low))/A)+(a+b)
    rw [show A*(B*low+(A-1))=B*(A*low)+A*(A-1) by ring,
      land_fields (2*w) old _ low _ bounded lowFit,
      land_fields (2*w) old _ (A*low) _ bounded highFit,lsb,msb]
    have divides : A ∣ old &&& (A*low) := by
      rw [Nat.dvd_iff_mod_eq_zero]
      change (old &&& (2^w*low))%2^w=0
      rw [Nat.and_mod_two_pow,Nat.mul_mod_right,Nat.and_zero]
    obtain ⟨v,hv⟩ := divides
    rw [hv,show B*(A*v)+A*b=A*(B*v+b) by ring]
    simp only [Nat.mul_div_cancel_left _ pos]
    ring


theorem stripe_closed (w n : ℕ) : stripe w n=(2^(2*w*n)-1)/(2^w+1) := by
  let A:=2^w
  let B:=2^(2*w)
  have Apos : 0<A := Nat.two_pow_pos w
  have sq : B=A*A := by dsimp [B,A];rw [two_mul,pow_add]
  have eq : stripe w n*(A+1)+1=B^n := by
    induction n with
    | zero => simp [stripe,pack]
    | succ n ih =>
      change (B*stripe w n+(A-1))*(A+1)+1=B^(n+1)
      have small : A-1+1=A := Nat.sub_add_cancel Apos
      rw [pow_succ,← ih,sq]
      nlinarith only [small,congrArg (fun v : ℕ => v*A) small]
  rw [pow_mul]
  change stripe w n = (B^n-1)/(A+1)
  rw [← eq,Nat.add_one_sub_one,Nat.mul_div_cancel _ (by omega)]

def pairs : List ℕ → List (ℕ×ℕ)
  | [] => []
  | [a] => [(a,0)]
  | a::b::l => (a,b)::pairs l

theorem regroup (w : ℕ) (l : List ℕ) :
    pack (2^(2*w)) ((pairs l).map fun (a,b) => 2^w*b+a)=pack (2^w) l := by
  induction l using pairs.induct with
  | case1 => rfl
  | case2 a => simp [pairs,pack]
  | case3 a b l ih =>
    simp only [pairs,List.map_cons,pack,ih]
    have sq : 2^(2*w)=(2^w)*(2^w) := by rw [two_mul,pow_add]
    rw [sq];ring

theorem grouped_sum (l : List ℕ) :
    ((pairs l).map fun (a,b) => a+b).sum=l.sum := by
  induction l using pairs.induct with
  | case1 => rfl
  | case2 a => simp [pairs]
  | case3 a b l ih => simp [pairs,ih,add_assoc]

theorem pairs_size (l : List ℕ) : (pairs l).length=(l.length+1)/2 := by
  induction l using pairs.induct with
  | case1 => rfl
  | case2 a => simp [pairs]
  | case3 a b l ih => simp only [pairs,List.length_cons,ih];omega

theorem pairs_bound {l : List ℕ} {B : ℕ} (pos : 0<B) (good : ∀ i∈l,i<B) :
    ∀ p∈pairs l, p.1<B ∧ p.2<B := by
  induction l using pairs.induct with
  | case1 => simp [pairs]
  | case2 a => simpa [pairs,pos] using good a (by simp)
  | case3 a b l ih =>
    rintro p hp
    rcases List.mem_cons.mp hp with rfl|h
    · exact ⟨good a (by simp),good b (by simp)⟩
    · exact ih (fun z hz => good z (by simp [hz])) p h

/-- One broadword pass merges adjacent fields and preserves their digit sum. -/
theorem stage (w : ℕ) (pos : 0<w) (l : List ℕ) (good : ∀ i∈l,i<2^w) :
    ∃ l' : List ℕ, l'.length=(l.length+1)/2 ∧ l'.sum=l.sum ∧
      (∀ i∈l',i<2^(2*w)) ∧
      combine w ((l.length+1)/2) (pack (2^w) l)=pack (2^(2*w)) l' := by
  let ps:=pairs l
  have fit : ∀ p∈ps,p.1<2^w ∧ p.2<2^w := pairs_bound (Nat.two_pow_pos _) good
  refine ⟨ps.map (fun (a,b) => a+b),by simpa [ps] using pairs_size l,grouped_sum _,?_,?_⟩
  · intro i hi
    obtain ⟨⟨a,b⟩,h,rfl⟩ := List.mem_map.mp hi
    obtain ⟨ha,hb⟩ := fit (a,b) h
    change a+b<2^(2*w)
    have pow : 2≤2^w := Nat.le_self_pow (by omega) 2
    rw [two_mul,pow_add]
    have m := Nat.mul_le_mul_right (2^w) pow
    change a<2^w at ha
    change b<2^w at hb
    omega
  · rw [← pairs_size,← regroup w l]
    exact combine_pairs _ _ fit

theorem pack_mod (B : ℕ) (pos : 1<B) (l : List ℕ) :
    pack B l ≡ l.sum [MOD B-1] := by
  have one : B ≡ 1 [MOD B-1] := by
    have d : B-1 ∣ B-1 := dvd_refl _
    exact (Nat.modEq_iff_dvd' (by omega)).mpr d |>.symm
  induction l with
  | nil => rfl
  | cons a l ih =>
    simpa only [pack,List.sum_cons,one_mul,add_comm a] using (one.mul ih).add_right a


def binaryDigits : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,x => x%2::binaryDigits n (x/2)

private theorem digit_spec (n x : ℕ) (fit : x<2^n) :
    (binaryDigits n x).length=n ∧ (∀ e∈binaryDigits n x,e<2) ∧
    pack 2 (binaryDigits n x)=x ∧
    (binaryDigits n x).sum=x.bitIndices.length ∧ (binaryDigits n x).sum≤n := by
  induction n generalizing x with
  | zero =>
    have eq : x=0 := by simpa using fit
    simp [eq,binaryDigits,pack]
  | succ n ih =>
    have fit' : x/2<2^n := by rw [pow_succ] at fit;omega
    obtain ⟨len,all,packed,sum,low⟩ := ih (x/2) fit'
    simp only [binaryDigits,List.length_cons,List.mem_cons,List.sum_cons,pack]
    refine ⟨by omega,?_,by rw [packed,Nat.div_add_mod],?_,?_⟩
    · intro e he
      rcases he with rfl|h
      · omega
      · exact all _ h
    · rw [sum]
      rcases Nat.mod_two_eq_zero_or_one x with rem|rem
      · have xx : x=2*(x/2) := by omega
        rw [rem,zero_add]
        conv_rhs => rw [xx,Nat.bitIndices_two_mul,List.length_map]
      · have xx : x=2*(x/2)+1 := by omega
        rw [rem]
        conv_rhs => rw [xx,Nat.bitIndices_two_mul_add_one,List.length_cons,List.length_map]
        omega
    · omega

def fastCombine (w n x : ℕ) : ℕ :=
  let stripe := (2^(2*w*n)-1)/(2^w+1)
  (x &&& stripe) + ((x &&& (2^w*stripe))/2^w)

def passes : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,x => x
  | depth+1,w,n,x => passes depth (2*w) ((n+1)/2) (fastCombine w ((n+1)/2) x)

private theorem passes_spec (d w : ℕ) (pos : 0<w) (l : List ℕ) (good : ∀ i∈l,i<2^w) :
    ∃ l' : List ℕ, l'.sum=l.sum ∧
      passes d w l.length (pack (2^w) l) = pack (2^(2^d*w)) l' := by
  induction d generalizing w l with
  | zero => exact ⟨l,rfl,by simp [passes]⟩
  | succ d ih =>
    obtain ⟨next,len,total,ok,packed⟩ := stage w pos l good
    rw [passes]
    have eq (n x : ℕ) : fastCombine w n x=combine w n x := by
      simp only [fastCombine,combine,stripe_closed]
    rw [eq,packed,← len]
    obtain ⟨fin,sum,eval⟩ := ih (2*w) (by omega) next ok
    exact ⟨fin,sum.trans total,by rw [eval,pow_succ];congr 2 <;> ring⟩

/-- Five broadword passes leave 32-bit counts in 32-bit fields. Reduction
modulo 2^32-1 then sums those fields exactly when the input fits below the
modulus in bit length. -/
theorem fast_population (n x : ℕ) (fit : x<2^n) (cap : n<4294967295) :
    passes 5 1 n x % 4294967295=x.bitIndices.length := by
  let l:=binaryDigits n x
  obtain ⟨ln,ok,packed,sum,low⟩ := digit_spec n x fit
  obtain ⟨out,s,acc⟩ := passes_spec 5 1 (by decide) l ok
  have eql : passes 5 1 n x =pack 4294967296 out := by
    change (binaryDigits n x).length=n at ln
    dsimp only [l] at acc
    rwa [ln,pow_one,packed] at acc
  have modv := pack_mod 4294967296 (by decide) out
  change pack 4294967296 out % 4294967295 = out.sum % 4294967295 at modv
  rw [eql,modv,s,Nat.mod_eq_of_lt (low.trans_lt cap),sum]

end PrimeFourthFields

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset

theorem rows_whole (B : ℕ) (ps : List ℕ) (k i : ℕ) (hi : i≤B) :
    (rows B ps k).testBit i=(whole (ps.map fun p => p^4/240) k).testBit i := by
  induction ps generalizing k i with
  | nil => rfl
  | cons p ps ih =>
    cases k with
    | zero => exact ih _ _ hi
    | succ k =>
      rw [rows,List.map_cons,whole,Nat.testBit_or,Nat.testBit_or,Nat.testBit_and,
        Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
      rw [ih _ _ hi,ih _ _ (Nat.sub_le _ _ |>.trans hi)]
      simp [show i<B+1 by omega]

theorem row_reverse (B : ℕ) (k i : ℕ) (hi : i≤B) :
    (rows B primes k).testBit i=(rows B primes.reverse k).testBit i := by
  have nd : primes.Nodup := sort_nodup _ _
  apply Bool.eq_iff_iff.mpr
  rw [row_spec B _ nd k i hi,row_spec B _ (List.nodup_reverse.mpr nd) k i hi]
  simp

def weights := primes.reverse.map (fun p => p^4/240)

end PrimeFourthBand

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset
open scoped Classical

theorem discard_large (w j k : ℕ) (heavy light : List ℕ)
    (skip : ∀ d∈heavy, j<d/w) :
    chunk w (heavy++light) k j=chunk w light k j := by
  induction heavy generalizing k with
  | nil => rfl
  | cons d ds ih =>
    have rest : ∀ e∈ds, j<e/w := fun e he => skip e (List.mem_cons_of_mem _ he)
    have first := skip d List.mem_cons_self
    cases k with
    | zero => exact ih _ rest
    | succ k => simpa only [List.cons_append,chunk,shiftInto,if_pos first,Nat.or_zero] using ih (k+1) rest

end PrimeFourthBand

namespace PrimeFourthWide

/-- The kernel's binary shift can build the full cutoff mask directly. -/
def widePow (n : ℕ) : ℕ := 1 <<< n

theorem widePow_eq (n : ℕ) : widePow n=2^n := by simp [widePow,Nat.shiftLeft_eq]

end PrimeFourthWide

namespace PrimeFourthWide
open PrimeFourthChunks PrimeFourthFields

def wideShift (x n : ℕ) : ℕ := x <<< n

theorem wideShift_eq (x n : ℕ) : wideShift x n=x <<< n := rfl

def clipped (mask d x : ℕ) := (wideShift x d) &&& mask

def accumulate (mask d : ℕ) (old : List ℕ) :=
  List.zipWith (fun self prev => self ||| clipped mask d prev) old (0::old)

def tableWide (b K : ℕ) (ds : List ℕ) : List ℕ :=
  ds.foldr (accumulate (widePow b-1)) (1::List.replicate K 0)

def broad (w n x : ℕ) : ℕ :=
  let stripe := (widePow (2*w*n)-1)/(2^w+1)
  (x &&& stripe) + ((x &&& (2^w*stripe))/2^w)

def stages : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,x => x
  | d+1,w,n,x => stages d (2*w) ((n+1)/2) (broad w ((n+1)/2) x)

theorem stages_eq (d w n x : ℕ) : stages d w n x=passes d w n x := by
  induction d generalizing w n x with
  | zero => rfl
  | succ d ih => simp only [stages,passes,ih,broad,fastCombine,widePow_eq]

def ones (n x : ℕ) := stages 5 1 n x % 4294967295

theorem ones_eq (n x : ℕ) (fit : x<2^n) (cap : n<4294967295) :
    ones n x=x.bitIndices.length := by
  rw [ones,stages_eq,fast_population n x fit cap]

end PrimeFourthWide

namespace PrimeFourthWide
open PrimeFourthChunks PrimeFourthBand

private theorem size_acc (mask d : ℕ) (old : List ℕ) :
    (accumulate mask d old).length=old.length := by simp [accumulate]

theorem size_table (b K : ℕ) (ds : List ℕ) : (tableWide b K ds).length=K+1 := by
  induction ds with
  | nil => simp [tableWide]
  | cons d ds ih => exact (size_acc _ _ _).trans ih

private theorem lookup_zero {mask d : ℕ} (old : List ℕ) (pos : 0<old.length) :
    (accumulate mask d old)[0]?.getD 0=old[0]?.getD 0 := by
  rw [List.getElem?_eq_getElem (by simpa [size_acc] using pos),List.getElem?_eq_getElem pos]
  simp [accumulate,List.getElem_zipWith,clipped,wideShift_eq]

private theorem lookup_succ {mask d k : ℕ} (old : List ℕ) (pos : k+1<old.length) :
    (accumulate mask d old)[k+1]?.getD 0=
    old[k+1]?.getD 0 ||| clipped mask d (old[k]?.getD 0) := by
  rw [List.getElem?_eq_getElem (by simpa [size_acc] using pos),List.getElem?_eq_getElem pos,
    List.getElem?_eq_getElem (by omega)]
  simp [accumulate,List.getElem_zipWith]

private theorem extend (b d x y : ℕ) :
    segment b (x ||| (y <<< d)) 0 =
      segment b x 0 ||| clipped (widePow b-1) d (segment b y 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [segment_bit,Nat.testBit_or,clipped,wideShift_eq,Nat.testBit_and,
    widePow_eq,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft,zero_mul,zero_add]
  by_cases fit : i<b
  · have lower : i-d<b := by omega
    simp [fit,lower]
  · simp [fit]

theorem table_correct (b K : ℕ) (ds : List ℕ) (hb : 0<b) {k : ℕ} (hk : k≤K) :
    (tableWide b K ds)[k]?.getD 0=segment b (whole ds k) 0 := by
  induction ds generalizing k with
  | nil =>
    cases k with
    | zero => simp [tableWide,whole,PrimeFourthChunks.segment,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (Nat.one_lt_two_pow hb.ne')]
    | succ k =>
      have below : k<K := by omega
      simp [tableWide,whole,PrimeFourthChunks.segment,List.getElem?_replicate,below]
  | cons d ds ih =>
    change (accumulate (widePow b-1) d (tableWide b K ds))[k]?.getD 0=_
    cases k with
    | zero =>
      rw [lookup_zero (tableWide b K ds) (by rw [size_table];omega),whole]
      exact ih (by omega)
    | succ k =>
      rw [lookup_succ _ (by rw [size_table];omega),ih hk,ih (k:=k) (by omega),whole,extend]

end PrimeFourthWide

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset

def primeList : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761]


theorem nd_primes : primeList.Nodup := by decide +kernel
theorem sorted_primes : primeList.Pairwise (·≤·) := by decide +kernel
theorem upper_primes : ∀ x∈primeList, x≤763 := by decide +kernel
end PrimeFourthBand

namespace PrimeFourthBand
theorem piece0 : ∀ j : Fin 32, (7 ≤ 0+j.val ∧ (0+j.val).Prime) ↔ 0+j.val∈primeList := by decide +kernel
theorem piece32 : ∀ j : Fin 32, (7 ≤ 32+j.val ∧ (32+j.val).Prime) ↔ 32+j.val∈primeList := by decide +kernel
theorem piece64 : ∀ j : Fin 32, (7 ≤ 64+j.val ∧ (64+j.val).Prime) ↔ 64+j.val∈primeList := by decide +kernel
theorem piece96 : ∀ j : Fin 32, (7 ≤ 96+j.val ∧ (96+j.val).Prime) ↔ 96+j.val∈primeList := by decide +kernel
theorem piece128 : ∀ j : Fin 32, (7 ≤ 128+j.val ∧ (128+j.val).Prime) ↔ 128+j.val∈primeList := by decide +kernel
theorem piece160 : ∀ j : Fin 32, (7 ≤ 160+j.val ∧ (160+j.val).Prime) ↔ 160+j.val∈primeList := by decide +kernel
theorem piece192 : ∀ j : Fin 32, (7 ≤ 192+j.val ∧ (192+j.val).Prime) ↔ 192+j.val∈primeList := by decide +kernel
theorem piece224 : ∀ j : Fin 32, (7 ≤ 224+j.val ∧ (224+j.val).Prime) ↔ 224+j.val∈primeList := by decide +kernel
theorem piece256 : ∀ j : Fin 32, (7 ≤ 256+j.val ∧ (256+j.val).Prime) ↔ 256+j.val∈primeList := by decide +kernel
theorem piece288 : ∀ j : Fin 32, (7 ≤ 288+j.val ∧ (288+j.val).Prime) ↔ 288+j.val∈primeList := by decide +kernel
theorem piece320 : ∀ j : Fin 32, (7 ≤ 320+j.val ∧ (320+j.val).Prime) ↔ 320+j.val∈primeList := by decide +kernel
theorem piece352 : ∀ j : Fin 32, (7 ≤ 352+j.val ∧ (352+j.val).Prime) ↔ 352+j.val∈primeList := by decide +kernel
theorem piece384 : ∀ j : Fin 32, (7 ≤ 384+j.val ∧ (384+j.val).Prime) ↔ 384+j.val∈primeList := by decide +kernel
theorem piece416 : ∀ j : Fin 32, (7 ≤ 416+j.val ∧ (416+j.val).Prime) ↔ 416+j.val∈primeList := by decide +kernel
theorem piece448 : ∀ j : Fin 32, (7 ≤ 448+j.val ∧ (448+j.val).Prime) ↔ 448+j.val∈primeList := by decide +kernel
theorem piece480 : ∀ j : Fin 32, (7 ≤ 480+j.val ∧ (480+j.val).Prime) ↔ 480+j.val∈primeList := by decide +kernel
theorem piece512 : ∀ j : Fin 32, (7 ≤ 512+j.val ∧ (512+j.val).Prime) ↔ 512+j.val∈primeList := by decide +kernel
theorem piece544 : ∀ j : Fin 32, (7 ≤ 544+j.val ∧ (544+j.val).Prime) ↔ 544+j.val∈primeList := by decide +kernel
theorem piece576 : ∀ j : Fin 32, (7 ≤ 576+j.val ∧ (576+j.val).Prime) ↔ 576+j.val∈primeList := by decide +kernel
theorem piece608 : ∀ j : Fin 32, (7 ≤ 608+j.val ∧ (608+j.val).Prime) ↔ 608+j.val∈primeList := by decide +kernel
theorem piece640 : ∀ j : Fin 32, (7 ≤ 640+j.val ∧ (640+j.val).Prime) ↔ 640+j.val∈primeList := by decide +kernel
theorem piece672 : ∀ j : Fin 32, (7 ≤ 672+j.val ∧ (672+j.val).Prime) ↔ 672+j.val∈primeList := by decide +kernel
theorem piece704 : ∀ j : Fin 32, (7 ≤ 704+j.val ∧ (704+j.val).Prime) ↔ 704+j.val∈primeList := by decide +kernel
theorem piece736 : ∀ j : Fin 28, (7 ≤ 736+j.val ∧ (736+j.val).Prime) ↔ 736+j.val∈primeList := by decide +kernel
theorem prime_table (i : Fin 764) : (7 ≤ i.val ∧ i.val.Prime) ↔ i.val∈primeList := by
  by_cases h0 : i.val<32
  · have e := piece0 ⟨i.val-0,by omega⟩
    simpa only [show 0+(i.val-0)=i.val by omega] using e
  by_cases h32 : i.val<64
  · have e := piece32 ⟨i.val-32,by omega⟩
    simpa only [show 32+(i.val-32)=i.val by omega] using e
  by_cases h64 : i.val<96
  · have e := piece64 ⟨i.val-64,by omega⟩
    simpa only [show 64+(i.val-64)=i.val by omega] using e
  by_cases h96 : i.val<128
  · have e := piece96 ⟨i.val-96,by omega⟩
    simpa only [show 96+(i.val-96)=i.val by omega] using e
  by_cases h128 : i.val<160
  · have e := piece128 ⟨i.val-128,by omega⟩
    simpa only [show 128+(i.val-128)=i.val by omega] using e
  by_cases h160 : i.val<192
  · have e := piece160 ⟨i.val-160,by omega⟩
    simpa only [show 160+(i.val-160)=i.val by omega] using e
  by_cases h192 : i.val<224
  · have e := piece192 ⟨i.val-192,by omega⟩
    simpa only [show 192+(i.val-192)=i.val by omega] using e
  by_cases h224 : i.val<256
  · have e := piece224 ⟨i.val-224,by omega⟩
    simpa only [show 224+(i.val-224)=i.val by omega] using e
  by_cases h256 : i.val<288
  · have e := piece256 ⟨i.val-256,by omega⟩
    simpa only [show 256+(i.val-256)=i.val by omega] using e
  by_cases h288 : i.val<320
  · have e := piece288 ⟨i.val-288,by omega⟩
    simpa only [show 288+(i.val-288)=i.val by omega] using e
  by_cases h320 : i.val<352
  · have e := piece320 ⟨i.val-320,by omega⟩
    simpa only [show 320+(i.val-320)=i.val by omega] using e
  by_cases h352 : i.val<384
  · have e := piece352 ⟨i.val-352,by omega⟩
    simpa only [show 352+(i.val-352)=i.val by omega] using e
  by_cases h384 : i.val<416
  · have e := piece384 ⟨i.val-384,by omega⟩
    simpa only [show 384+(i.val-384)=i.val by omega] using e
  by_cases h416 : i.val<448
  · have e := piece416 ⟨i.val-416,by omega⟩
    simpa only [show 416+(i.val-416)=i.val by omega] using e
  by_cases h448 : i.val<480
  · have e := piece448 ⟨i.val-448,by omega⟩
    simpa only [show 448+(i.val-448)=i.val by omega] using e
  by_cases h480 : i.val<512
  · have e := piece480 ⟨i.val-480,by omega⟩
    simpa only [show 480+(i.val-480)=i.val by omega] using e
  by_cases h512 : i.val<544
  · have e := piece512 ⟨i.val-512,by omega⟩
    simpa only [show 512+(i.val-512)=i.val by omega] using e
  by_cases h544 : i.val<576
  · have e := piece544 ⟨i.val-544,by omega⟩
    simpa only [show 544+(i.val-544)=i.val by omega] using e
  by_cases h576 : i.val<608
  · have e := piece576 ⟨i.val-576,by omega⟩
    simpa only [show 576+(i.val-576)=i.val by omega] using e
  by_cases h608 : i.val<640
  · have e := piece608 ⟨i.val-608,by omega⟩
    simpa only [show 608+(i.val-608)=i.val by omega] using e
  by_cases h640 : i.val<672
  · have e := piece640 ⟨i.val-640,by omega⟩
    simpa only [show 640+(i.val-640)=i.val by omega] using e
  by_cases h672 : i.val<704
  · have e := piece672 ⟨i.val-672,by omega⟩
    simpa only [show 672+(i.val-672)=i.val by omega] using e
  by_cases h704 : i.val<736
  · have e := piece704 ⟨i.val-704,by omega⟩
    simpa only [show 704+(i.val-704)=i.val by omega] using e
  have e := piece736 ⟨i.val-736,by omega⟩
  simpa only [show 736+(i.val-736)=i.val by omega] using e
end PrimeFourthBand

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset
theorem primeSet_eq : ((Icc 7 763).filter Nat.Prime)=primeList.toFinset := by
  ext i
  simp only [mem_filter,mem_Icc,List.mem_toFinset]
  by_cases hi : i<764
  · have e := prime_table ⟨i,hi⟩
    change (7 ≤ i ∧ i.Prime) ↔ i∈primeList at e
    have top : i≤763 := by omega
    tauto
  · constructor
    · rintro ⟨⟨_,le⟩,_⟩;omega
    · intro h;have := upper_primes i h;omega
end PrimeFourthBand

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset
theorem primes_explicit : primes=primeList :=
  (congrArg (fun S : Finset ℕ => S.sort (·≤·)) primeSet_eq).trans
    ((List.toFinset_sort (·≤·) nd_primes).mpr sorted_primes)

end PrimeFourthBand

namespace PrimeFourthCover
def W (p : ℕ) := p^4/240
end PrimeFourthCover

namespace PrimeFourthCover
open Finset PrimeFourthRows PrimeFourthBand

def Reach (k q : ℕ) : Prop := ∃ T ⊆ primes.toFinset, T.card=k ∧ ∑ p ∈ T, W p=q

end PrimeFourthCover






namespace PrimeFourthCover
open Finset
open scoped Classical

noncomputable def missed (r : ℕ) : ℕ :=
  ((range (340250525752/240+1)).filter (fun q => 240*q+r≤340250525752 ∧
    0<240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card

end PrimeFourthCover

namespace PrimeFourthWindows

def trim (x c : ℕ) : ℕ := if x >>> c=0 then x else x &&& ((1 <<< c)-1)

def value (c d a b : ℕ) : ℕ :=
  if c=0 then 0 else (trim a c ||| (if c≤d then 0 else (trim b (c-d)) <<< d))

def applyCells : List (ℕ×ℕ) → List ℕ → ℕ → List ℕ
  | [],_,_ => []
  | (c,d)::cs,old,lower =>
      value c d (old.headD 0) lower :: applyCells cs old.tail (old.headD 0)

def finalRow (steps : List (List (ℕ×ℕ))) :=
  steps.foldl (fun old cs => applyCells cs old 0) [1]

end PrimeFourthWindows

namespace PrimeFourthWindows

theorem trim_bit (x c i : ℕ) : (trim x c).testBit i=(decide (i<c) && x.testBit i) := by
  by_cases short : x >>> c=0
  · rw [trim,if_pos short]
    by_cases fit : i<c
    · simp [fit]
    · have eq : (x >>> c).testBit (i-c)=x.testBit i := by
        rw [Nat.testBit_shiftRight,Nat.add_sub_of_le (Nat.le_of_not_lt fit)]
      rw [short,Nat.zero_testBit] at eq
      simp [fit,eq.symm]
  · rw [trim,if_neg short,Nat.testBit_and,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,Bool.and_comm]

theorem value_bit (c d a b i : ℕ) (hi : i<c) :
    (value c d a b).testBit i = (a.testBit i || (decide (d ≤ i) && b.testBit (i-d))) := by
  have pos : c≠0 := by omega
  rw [value,if_neg pos,Nat.testBit_or,trim_bit]
  by_cases out : c≤d
  · simp [out,hi,show ¬d ≤ i by omega]
  · rw [if_neg out,Nat.testBit_shiftLeft,trim_bit]
    by_cases under : d ≤ i
    · simp [hi,under,show i-d<c-d by omega]
    · simp [hi,under]

def field (xs : List ℕ) (k : ℕ) := xs[k]?.getD 0

theorem field_head (xs : List ℕ) : field xs 0=xs.headD 0 := by cases xs <;> rfl

theorem field_tail (xs : List ℕ) (k : ℕ) : field xs.tail k=field xs (k+1) := by cases xs <;> rfl

theorem size_cells (cs : List (ℕ×ℕ)) (old : List ℕ) (p : ℕ) :
    (applyCells cs old p).length=cs.length := by
  induction cs generalizing old p with
  | nil => rfl
  | cons cell cs ih => rcases cell with ⟨c,d⟩;simp [applyCells,ih]

theorem cell_index (cs : List (ℕ×ℕ)) (old : List ℕ) (lower k : ℕ) (hk : k<cs.length) :
    field (applyCells cs old lower) k=
      value (cs[k].1) (cs[k].2) (field old k) (if k=0 then lower else field old (k-1)) := by
  induction cs generalizing old lower k with
  | nil => simp at hk
  | cons cell cs ih =>
    rcases cell with ⟨c,d⟩
    cases k with
    | zero => cases old <;> rfl
    | succ k =>
      change field (applyCells cs old.tail (old.headD 0)) k=_
      rw [ih _ _ k (by simpa using hk)]
      simp only [List.getElem_cons_succ,field_tail,Nat.succ_ne_zero,if_false,Nat.add_one_sub_one]
      cases k <;> simp [field_head]

end PrimeFourthWindows

namespace PrimeFourthWindows

abbrev Shape := List (ℕ×ℕ)
def slot (cs : Shape) (k : ℕ) := cs[k]?.getD (0,0)

def fullStep (cs : Shape) (old : List ℕ) : List ℕ :=
  List.ofFn (n:=cs.length) fun k =>
    field old k.val ||| ((if k.val=0 then 0 else field old (k.val-1)) <<< (cs[k].2))

def safe (old cs : Shape) : Bool :=
  (List.range cs.length).all fun k =>
    let (c,d) := slot cs k
    decide ((k≥old.length ∨ c≤(slot old k).1) ∧
       (k=0 ∨ k-1≥old.length ∨ c≤d+(slot old (k-1)).1))

structure Accurate (shape : Shape) (packed actual : List ℕ) : Prop where
  psize : packed.length=shape.length
  asize : actual.length=shape.length
  bits : ∀ k i, k<shape.length → i<(slot shape k).1 →
    (field packed k).testBit i=(field actual k).testBit i

private theorem arbitrary {ss : Shape} {xs ys : List ℕ} (ok : Accurate ss xs ys)
    (k i : ℕ) (within : k≥ss.length ∨ i<(slot ss k).1) :
    (field xs k).testBit i=(field ys k).testBit i := by
  rcases within with out|inside
  · rw [field,field,List.getElem?_eq_none (by have := ok.psize;omega),List.getElem?_eq_none (by have := ok.asize;omega)]
  · by_cases yes : k<ss.length
    · exact ok.bits k i yes inside
    · have a : xs[k]?=none := List.getElem?_eq_none (by have := ok.psize;omega)
      have b : ys[k]?=none := List.getElem?_eq_none (by have := ok.asize;omega)
      simp [field,a,b]

theorem accurate_step {old cs : Shape} {xs ys : List ℕ} (ok : Accurate old xs ys)
    (valid : safe old cs=true) :
    Accurate cs (applyCells cs xs 0) (fullStep cs ys) := by
  refine ⟨size_cells _ _ _,by simp [fullStep],?_⟩
  intro k i hk hi
  have rule := of_decide_eq_true (List.all_eq_true.mp valid k (List.mem_range.mpr hk))
  change (k≥old.length ∨ (slot cs k).1≤(slot old k).1) ∧
    (k=0 ∨ k-1≥old.length ∨ (slot cs k).1≤(slot cs k).2+(slot old (k-1)).1) at rule
  have here : slot cs k=cs[k] := by simp [slot,List.getElem?_eq_getElem hk]
  rw [here] at hi rule
  rw [cell_index _ _ _ _ hk,value_bit _ _ _ _ _ hi]
  have wide : field (fullStep cs ys) k =
      field ys k ||| ((if k=0 then 0 else field ys (k-1)) <<< cs[k].2) := by
    have idx : k<(fullStep cs ys).length := by simpa only [fullStep,List.length_ofFn] using hk
    change ((fullStep cs ys)[k]?.getD 0)=_
    rw [List.getElem?_eq_getElem idx]
    simp only [Option.getD_some,fullStep,List.getElem_ofFn]
    rfl
  rw [wide,Nat.testBit_or,Nat.testBit_shiftLeft,arbitrary ok k i (by omega)]
  by_cases use : cs[k].2 ≤ i
  · by_cases zero : k=0
    · simp [zero]
    · have good : k-1≥old.length ∨ i-cs[k].2<(slot old (k-1)).1 := by omega
      simp only [zero,if_false,arbitrary ok _ _ good]
  · simp [use]

end PrimeFourthWindows

namespace PrimeFourthWindows

def validChain : Shape → List Shape → Bool
  | _,[] => true
  | old,cs::tail => safe old cs && validChain cs tail

def terminal : Shape → List Shape → Shape
  | old,[] => old
  | _,cs::tail => terminal cs tail

theorem verified_chain {old : Shape} {xs ys : List ℕ} (ok : Accurate old xs ys)
    (steps : List Shape) (checks : validChain old steps=true) :
    Accurate (terminal old steps)
      (steps.foldl (fun acc cs => applyCells cs acc 0) xs)
      (steps.foldl (fun acc cs => fullStep cs acc) ys) := by
  induction steps generalizing old xs ys with
  | nil => exact ok
  | cons cs ss ih =>
    obtain ⟨next,rest⟩ := Bool.and_eq_true_iff.mp checks
    exact ih (accurate_step ok next) rest

theorem output_bits (guard : ℕ) (steps : List Shape)
    (checks : validChain [(guard,0)] steps=true) {T i : ℕ}
    (present : T<(terminal [(guard,0)] steps).length)
    (lim : i<(slot (terminal [(guard,0)] steps) T).1) :
    (field (finalRow steps) T).testBit i=
    (field (steps.foldl (fun acc cs => fullStep cs acc) [1]) T).testBit i := by
  have initial : Accurate [(guard,0)] [1] [1] := ⟨rfl,rfl,by intros;rfl⟩
  exact (verified_chain initial steps checks).bits _ _ present lim

end PrimeFourthWindows

namespace PrimeFourthWindows
open PrimeFourthChunks

private theorem field_out (xs : List ℕ) (k : ℕ) (out : xs.length≤k) : field xs k=0 := by
  simp [field,List.getElem?_eq_none out]

theorem full_size (cs : Shape) (old : List ℕ) : (fullStep cs old).length=cs.length := List.length_ofFn

theorem full_field (cs : Shape) (old : List ℕ) (k : ℕ) (hk : k<cs.length) :
    field (fullStep cs old) k=field old k ||| ((if k=0 then 0 else field old (k-1)) <<< cs[k].2) := by
  have idx : k<(fullStep cs old).length := by simpa only [full_size] using hk
  change ((fullStep cs old)[k]?.getD 0)=_
  rw [List.getElem?_eq_getElem idx]
  simp only [fullStep,Option.getD_some,List.getElem_ofFn]
  rfl

private theorem double_shift (x a b : ℕ) : (x <<< a) <<< b=x <<< (a+b) := by
  simp only [Nat.shiftLeft_eq,pow_add,mul_assoc]

def aligned (K : ℕ) (base : ℕ → ℕ) (d : ℕ) (old : ℕ) (cs : Shape) : Bool :=
  decide (cs.length=min (old+1) (K+1)) &&
  (List.range (cs.length-1)).all fun j => decide (base j+d=base (j+1)+(slot cs (j+1)).2)

theorem advance_raw (K : ℕ) (base : ℕ → ℕ) {ds : List ℕ} {ys : List ℕ} {d : ℕ} {cs : Shape}
    (inv : ∀ k≤K, whole ds k=field ys k <<< base k)
    (ok : aligned K base d ys.length cs=true) (k : ℕ) (hk : k≤K) :
    whole (d::ds) k=field (fullStep cs ys) k <<< base k := by
  obtain ⟨len,check⟩ := Bool.and_eq_true_iff.mp ok
  have size : cs.length=min (ys.length+1) (K+1) := of_decide_eq_true len
  by_cases has : k<cs.length
  · rw [full_field cs ys k has]
    cases k with
    | zero => simp [whole,inv _ (by omega)]
    | succ k =>
      have t := of_decide_eq_true (List.all_eq_true.mp check k (List.mem_range.mpr (by omega)))
      have e : base k+d=base (k+1)+cs[k+1].2 := by simpa [slot,List.getElem?_eq_getElem has] using t
      rw [whole,inv _ hk,inv _ (by omega),Nat.shiftLeft_or_distrib]
      simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,double_shift,e,add_comm (base (k+1))]
  · have far : ys.length<k := by omega
    rw [field_out (fullStep cs ys) k (by rw [full_size];omega),Nat.zero_shiftLeft]
    cases k with
    | zero => omega
    | succ k =>
      rw [whole,inv _ hk,inv k (by omega),field_out ys k (by omega),field_out ys (k+1) (by omega)]
      simp

end PrimeFourthWindows

namespace PrimeFourthWindows
open PrimeFourthChunks

def compatible (K : ℕ) (base : ℕ → ℕ) : ℕ → List ℕ → List Shape → Bool
  | _,[],[] => true
  | n,d::ds,cs::steps => aligned K base d n cs && compatible K base cs.length ds steps
  | _,_,_ => false

theorem chain_raw (K : ℕ) (base : ℕ → ℕ) (ds : List ℕ) (steps : List Shape) {ys old : List ℕ}
    (known : ∀ k≤K, whole old k=field ys k <<< base k)
    (ok : compatible K base ys.length ds steps=true) :
    ∀ k≤K, whole (ds.reverse++old) k=
      field (steps.foldl (fun acc cs => fullStep cs acc) ys) k <<< base k := by
  induction ds generalizing ys old steps with
  | nil =>
    cases steps with
    | nil => simpa using known
    | cons _ _ => simp [compatible] at ok
  | cons d ds ih =>
    cases steps with
    | nil => simp [compatible] at ok
    | cons cs steps =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      have here := advance_raw K base known a
      have rest := ih steps here (by simpa only [full_size] using b)
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.foldl_cons] using rest

theorem all_raw (K : ℕ) (base : ℕ → ℕ) (at0 : base 0=0)
    (ds : List ℕ) (steps : List Shape) (ok : compatible K base 1 ds steps=true)
    (k : ℕ) (hk : k≤K) :
    whole ds.reverse k=field (steps.foldl (fun acc cs => fullStep cs acc) [1]) k <<< base k := by
  have start (j : ℕ) (_ : j≤K) : whole [] j=field [1] j <<< base j := by
    cases j with
    | zero => simp [whole,field,at0]
    | succ j => simp [whole,field]
  simpa only [List.append_nil] using chain_raw K base ds steps start ok k hk

theorem final_bit (K : ℕ) (base : ℕ → ℕ) (at0 : base 0=0) (ds : List ℕ) (steps : List Shape)
    (ok : compatible K base 1 ds steps=true) (guard : ℕ)
    (valid : validChain [(guard,0)] steps=true) {k i : ℕ} (hk : k≤K)
    (present : k<(terminal [(guard,0)] steps).length)
    (width : i<(slot (terminal [(guard,0)] steps) k).1) :
    (whole ds.reverse k).testBit (base k+i) = (field (finalRow steps) k).testBit i := by
  rw [all_raw K base at0 ds steps ok k hk,Nat.testBit_shiftLeft,
    Nat.add_sub_cancel_left,decide_eq_true (Nat.le_add_right _ _),Bool.true_and]
  exact (output_bits guard steps valid present width).symm

end PrimeFourthWindows

namespace PrimeFourthWindows
open PrimeFourthChunks PrimeFourthWide PrimeFourthRows PrimeFourthBand Finset
open scoped Classical

def marked (b : ℕ) (steps : List Shape) (base : ℕ → ℕ) (r : ℕ) : ℕ :=
  let out:=finalRow steps
  ((field out (r-97) <<< base (r-97)) ||| (field out (r-81) <<< base (r-81)) |||
    (field out (r-145) <<< (base (r-145)+2))) &&& ((1 <<< b)-1)

theorem shifted_bit (K : ℕ) (base : ℕ → ℕ) (at0 : base 0=0) (ds : List ℕ) (steps : List Shape)
    (ok : compatible K base 1 ds steps=true) (guard : ℕ)
    (valid : validChain [(guard,0)] steps=true) {k q b h : ℕ} (hk : k≤K)
    (present : k<(terminal [(guard,0)] steps).length)
    (cap : b ≤ base k+h+(slot (terminal [(guard,0)] steps) k).1) (lo : q<b) :
    ((whole ds.reverse k) <<< h).testBit q =
      (field (finalRow steps) k <<< (base k+h)).testBit q := by
  rw [all_raw K base at0 ds steps ok k hk]
  have join (x : ℕ) : (x <<< base k) <<< h=x <<< (base k+h) := by
    simp only [Nat.shiftLeft_eq,pow_add,mul_assoc]
  rw [join,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
  by_cases enough : base k+h≤q
  · simp only [decide_eq_true enough,Bool.true_and]
    exact (output_bits guard steps valid present (by omega)).symm
  · simp [enough]

def ready (K guard b r : ℕ) (base : ℕ → ℕ) (steps : List Shape) : Bool :=
  [(r-97,0),(r-81,0),(r-145,2)].all fun (k,h) =>
    decide (k≤K ∧ k<(terminal [(guard,0)] steps).length ∧
      b≤base k+h+(slot (terminal [(guard,0)] steps) k).1)

theorem bit_matches (K guard b r : ℕ) (base : ℕ → ℕ) (at0 : base 0=0)
    (ds : List ℕ) (same : weights=ds.reverse) (steps : List Shape)
    (check : compatible K base 1 ds steps=true) (valid : validChain [(guard,0)] steps=true)
    (wanted : ready K guard b r base steps=true)
    (q : ℕ) (hq : q<b) (hr : 145≤r ∧ r≤152) (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔ (marked b steps base r).testBit q=true := by
  have conv (k h : ℕ) (mem : (k,h)∈[(r-97,0),(r-81,0),(r-145,2)]) :
      ((whole ds.reverse k) <<< h).testBit q=(field (finalRow steps) k <<< (base k+h)).testBit q := by
    obtain ⟨yes,present,cap⟩ := of_decide_eq_true (List.all_eq_true.mp wanted _ mem)
    exact shifted_bit K base at0 ds steps check guard valid yes present cap hq
  have a := conv (r-97) 0 (by simp)
  have c := conv (r-81) 0 (by simp)
  have d := conv (r-145) 2 (by simp)
  simp only [Nat.shiftLeft_zero,Nat.add_zero] at a c
  have row (k i : ℕ) (le : i≤340250525752/240) :
      (rows (340250525752/240) primes k).testBit i=(whole ds.reverse k).testBit i := calc
    _ = _ := row_reverse _ k i le
    _ = (whole weights k).testBit i := rows_whole _ _ k i le
    _ = _ := congrArg (fun l => (whole l k).testBit i) same
  rw [special_rows _ _ hr lim,row _ _ (by omega),row _ _ (by omega),row _ _ (by omega)]
  rw [marked,Nat.testBit_and,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow_sub_one,
    decide_eq_true hq,Bool.and_true,Nat.testBit_or,Nat.testBit_or,←a,←c,←d,Nat.testBit_shiftLeft]
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  simp only [or_assoc]

theorem counted_below (K guard b r : ℕ) (base : ℕ → ℕ) (at0 : base 0=0)
    (ds : List ℕ) (same : weights=ds.reverse) (steps : List Shape)
    (check : compatible K base 1 ds steps=true) (valid : validChain [(guard,0)] steps=true)
    (wanted : ready K guard b r base steps=true) (hr : 145≤r ∧ r≤152)
    (maxb : 240*b+r≤340250525752) :
    ((range b).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card=
    b-ones b (marked b steps base r) := by
  let z:=marked b steps base r
  have fit : z<2^b := by
    dsimp [z,marked]
    rw [Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have number : ((range b).filter (fun q => OMA.S_oeis_a121571.Rep (240*q+r))).card=z.bitIndices.length := by
    rw [←List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n:=z))]
    apply congrArg Finset.card
    ext i
    rw [mem_filter,mem_range,List.mem_toFinset,Nat.mem_bitIndices]
    by_cases lo : i<b
    · simpa only [lo,true_and] using bit_matches K guard b r base at0 ds same steps check valid wanted i lo hr (by omega)
    · simp only [lo,false_and,false_iff, Bool.not_eq_true]
      dsimp only [z,marked]
      rw [Nat.testBit_and,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow_sub_one]
      simp [lo]
  have cnt := (range b).card_filter_add_card_filter_not (fun q => OMA.S_oeis_a121571.Rep (240*q+r))
  rw [card_range,number,←ones_eq b z fit (by omega)] at cnt
  change _=b-ones b z
  omega

end PrimeFourthWindows

namespace PrimeFourthWindows
open PrimeFourthWide

def capWord (x c : ℕ) : ℕ := if x >>> c=0 then x else x % (1 <<< c)

theorem capWord_eq (x c : ℕ) : capWord x c=trim x c := by
  simp only [capWord,trim,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]

def unionWord (a b : ℕ) : ℕ := if a=0 then b else if b=0 then a else a ||| b

theorem unionWord_eq (a b : ℕ) : unionWord a b=a ||| b := by
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [unionWord,ha,hb]

def cellWord (c d a b : ℕ) : ℕ :=
  if c=0 then 0 else if c≤d || b=0 then capWord a c else
    unionWord (capWord a c) ((capWord b (c-d)) <<< d)

theorem cellWord_eq (c d a b : ℕ) : cellWord c d a b=value c d a b := by
  by_cases z : c=0
  · simp [cellWord,value,z]
  by_cases large : c≤d
  · simp [cellWord,value,z,large,capWord_eq]
  by_cases empty : b=0
  · simp [cellWord,value,z,large,empty,capWord_eq,trim]
  · simp [cellWord,value,z,large,empty,capWord_eq,unionWord_eq]

def cellsWord : Shape → List ℕ → ℕ → List ℕ
  | [],_,_ => []
  | (c,d)::cs,old,lower =>
    cellWord c d (old.headD 0) lower :: cellsWord cs old.tail (old.headD 0)

theorem cellsWord_eq (cs : Shape) (old : List ℕ) (lower : ℕ) :
    cellsWord cs old lower=applyCells cs old lower := by
  induction cs generalizing lower old with
  | nil => rfl
  | cons a as ih => simp [cellsWord,applyCells,cellWord_eq,ih]

def fastRow (steps : List Shape) := steps.foldl (fun old cs => cellsWord cs old 0) [1]

theorem fastRow_eq (steps : List Shape) : fastRow steps=finalRow steps := by
  simp [fastRow,finalRow,cellsWord_eq]

def fastMarked (b : ℕ) (steps : List Shape) (base : ℕ → ℕ) (r : ℕ) : ℕ :=
  let out:=fastRow steps
  capWord (unionWord (unionWord (field out (r-97) <<< base (r-97))
    (field out (r-81) <<< base (r-81))) (field out (r-145) <<< (base (r-145)+2))) b

theorem cap_mask (x b : ℕ) : capWord x b=x &&& ((1 <<< b)-1) := by
  rw [capWord, Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
  split
  next small =>
    rw [Nat.mod_eq_of_lt]
    rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff] at small
    rcases small with h|h
    · exact False.elim (absurd h (Nat.two_pow_pos _).ne')
    · exact h
  next _ => rfl

theorem fastMarked_eq (b : ℕ) (ss : List Shape) (base : ℕ → ℕ) (r : ℕ) :
    fastMarked b ss base r=marked b ss base r := by
  simp only [fastMarked,marked,fastRow_eq,unionWord_eq,cap_mask]
end PrimeFourthWindows

namespace PrimeFourthWindows

theorem linkRules (K : ℕ) (base : ℕ → ℕ) (ds es : List ℕ) (xs ys : List Shape) (old : Shape)
    (a : compatible K base old.length ds xs=true)
    (b : validChain old xs=true)
    (rest : compatible K base (terminal old xs).length es ys=true ∧ validChain (terminal old xs) ys=true) :
    compatible K base old.length (ds++es) (xs++ys)=true ∧ validChain old (xs++ys)=true := by
  induction ds generalizing old xs with
  | nil =>
    cases xs with
    | nil => exact rest
    | cons _ _ => simp [compatible] at a
  | cons d ds ih =>
    cases xs with
    | nil => simp [compatible] at a
    | cons x xs =>
      obtain ⟨first,cs⟩ := Bool.and_eq_true_iff.mp a
      obtain ⟨safe1,safe2⟩ := Bool.and_eq_true_iff.mp b
      obtain ⟨cc,ss⟩ := ih xs x cs safe2 rest
      exact ⟨Bool.and_eq_true_iff.mpr ⟨first,cc⟩,Bool.and_eq_true_iff.mpr ⟨safe1,ss⟩⟩

end PrimeFourthWindows

namespace FullCountInput
open PrimeFourthBand PrimeFourthWindows
def inputs : List ℕ := [10, 61, 119, 348, 543, 1166, 2947, 3848, 7809, 11774, 14245, 20332, 32877, 50489, 57691, 83963, 105882, 118326, 162292, 197743, 261426, 368872, 433585, 468962, 546165, 588159, 679364, 1083936, 1227083, 1467814, 1555421, 2053685, 2166190, 2531555, 2941299, 3240818, 3732271, 4277607, 4472013, 5545264, 5781200, 6275577, 6534330, 8258831, 10304056, 11063491, 11458577, 12280398, 13595036, 14055844, 16538025, 18176960, 19934794, 21817143, 22473252, 24530581, 25978498, 26726033, 30708545, 37011975, 38978966, 39991354, 42075163, 50015053, 53741324, 60409697, 61814515, 64697512, 69209634, 75588028, 80653661, 85969737, 89656928, 95408521, 103502487, 107737340, 116595554, 128423603, 130893217, 143779788, 146467188, 154755766, 160473625, 169345680, 181741270, 188188231, 191475284, 198178383, 219346552, 234371394, 242166869, 258339575, 266723142, 279679019, 307000902, 311742141, 356925699, 373025107, 401060175, 418622279, 436754938, 442928057, 461840496, 494699149, 515237580, 536408990, 543609010, 565644440, 588343089, 603850478, 611718133, 660550758, 703429984, 712250315, 730139562, 757602647, 785833279, 795416501, 854769496, 875272801, 906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766, 1202831123, 1242700611, 1269825410, 1325404700, 1368271485, 1397421386]
theorem same : weights=inputs.reverse := by
  apply (congrArg (fun ps : List ℕ => ps.reverse.map (fun p => p^4/240)) primes_explicit).trans
  decide +kernel
end FullCountInput

namespace PrimeFourthUniversal
open Finset PrimeFourthRows PrimeFourthCover PrimeFourthBand PrimeFourthWindows PrimeFourthChunks
def offsets : List ℕ := [0,16,81,97,625,641,706,722]

def options (r : ℕ) : List (ℕ×ℕ) := (List.range 76).flatMap fun k =>
  (offsets.filter fun e => (e+k)%240=r).map fun e => (k,(e+k)/240)

theorem options_mem {r k h : ℕ} : (k,h)∈options r ↔
    k≤75 ∧ ∃ e∈offsets, (e+k)%240=r ∧ (e+k)/240=h := by
  simp only [options,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,
    decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨i,lo,e,⟨off,eq⟩,rfl,e2⟩
    exact ⟨by omega,e,off,eq,e2⟩
  · rintro ⟨lo,e,off,eq,hh⟩
    exact ⟨k,by omega,e,⟨off,eq⟩,rfl,hh⟩

private theorem offset_table : early.powerset.image (fun E => ∑ p∈E,p^4)=offsets.toFinset := by decide +kernel

theorem option_rows {r q : ℕ} (small : r<240) (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔
      ∃ k h, (k,h)∈options r ∧ h≤q ∧ (rows (340250525752/240) primes k).testBit (q-h)=true := by
  rw [rep_iff_rows lim]
  constructor
  · rintro ⟨E,sub,k,u,low,_,bit,eq⟩
    let e:=∑ p∈E,p^4
    have member : e∈offsets.toFinset := offset_table ▸ mem_image_of_mem _ (mem_powerset.mpr sub)
    change 240*q+r=e+240*u+k at eq
    refine ⟨k,(e+k)/240,options_mem.mpr ⟨low,e,List.mem_toFinset.mp member,by omega,rfl⟩,by omega,?_⟩
    rwa [show q-(e+k)/240=u by omega]
  · rintro ⟨k,h,known,lo,bit⟩
    obtain ⟨cap,e,mem,rem,div⟩ := options_mem.mp known
    have member : e∈early.powerset.image (fun E => ∑ p∈E,p^4) := offset_table ▸ List.mem_toFinset.mpr mem
    obtain ⟨E,sel,weight⟩ := mem_image.mp member
    exact ⟨E,mem_powerset.mp sel,k,q-h,cap,by omega,bit,by omega⟩

theorem option_whole {r q : ℕ} (small : r<240) (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔
      ∃ k h, (k,h)∈options r ∧ h≤q ∧ (whole weights k).testBit (q-h)=true := by
  rw [option_rows small lim]
  constructor <;> rintro ⟨k,h,mem,cut,bit⟩ <;> refine ⟨k,h,mem,cut,?_⟩
  · rwa [row_reverse _ _ _ (by omega),rows_whole _ _ _ _ (by omega)] at bit
  · rwa [row_reverse _ _ _ (by omega),rows_whole _ _ _ _ (by omega)]

theorem from_reach {r q k h : ℕ} (small : r<240) (lim : 240*q+r≤340250525752)
    (opt : (k,h)∈options r) (hi : h≤q) (reach : Reach k (q-h)) :
    OMA.S_oeis_a121571.Rep (240*q+r) := by
  exact (option_rows small lim).mpr ⟨k,h,opt,hi,(row_spec _ _ (sort_nodup _ _) _ _ (by omega)).mpr reach⟩
end PrimeFourthUniversal

namespace PrimeFourthUniversal
open Finset PrimeFourthBand PrimeFourthWindows PrimeFourthWide PrimeFourthChunks
open scoped Classical

def solo (r k h b K : ℕ) (base : ℕ → ℕ) := (options r).all fun (j,s) =>
  decide (j≤K ∧ ((j,s)=(k,h) ∨ b≤base j+s))

def answerWord (ss : List Shape) (k w : ℕ) := capWord (field (fastRow ss) k) w

theorem exclusive {r k h b K : ℕ} (base : ℕ → ℕ) (at0 : base 0=0)
    (ds : List ℕ) (same : weights=ds.reverse) (ss : List Shape)
    (match_ : compatible K base 1 ds ss=true) (guard : ℕ) (safe : validChain [(guard,0)] ss=true)
    (optionsOK : solo r k h b K base=true) (target : (k,h)∈options r)
    (inRange : k<(terminal [(guard,0)] ss).length)
    (cap : b≤base k+h+(slot (terminal [(guard,0)] ss) k).1)
    (small : r<240) (lim : 240*b+r≤340250525752) (q : ℕ) (within : q<b) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔
      base k+h≤q ∧ (answerWord ss k (b-(base k+h))).testBit (q-(base k+h))=true := by
  have rule (j s : ℕ) (opt : (j,s)∈options r) :
      j≤K ∧ ((j,s)=(k,h) ∨ b≤base j+s) :=
    of_decide_eq_true (List.all_eq_true.mp optionsOK (j,s) opt)
  have raw (j s : ℕ) (hk : j≤K) (hs : s≤q) (hit : (whole weights j).testBit (q-s)=true) :
      base j+s≤q := by
    rw [same,all_raw K base at0 ds ss match_ _ hk,Nat.testBit_shiftLeft] at hit
    obtain ⟨lo,_⟩ := Bool.and_eq_true_iff.mp hit
    have := of_decide_eq_true lo
    omega
  have transfer (enough : base k+h≤q) : (whole weights k).testBit (q-h)=
      (answerWord ss k (b-(base k+h))).testBit (q-(base k+h)) := by
    rw [answerWord,fastRow_eq,capWord_eq,trim_bit,decide_eq_true (by omega),Bool.true_and,same]
    rw [show q-h=base k+(q-(base k+h)) by omega]
    exact final_bit K base at0 ds ss match_ guard safe (rule k h target).1 inRange (by omega)
  rw [option_whole small (by omega)]
  constructor
  · rintro ⟨j,s,opt,hs,bit⟩
    have covered := raw j s (rule j s opt).1 hs bit
    rcases (rule j s opt).2 with eq|impossible
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨covered,(transfer covered).symm.trans bit⟩
    · omega
  · rintro ⟨enough,bit⟩
    exact ⟨k,h,target,by omega,(transfer enough).trans bit⟩

theorem count_word {P : ℕ → Prop} (b l word : ℕ) (size : word<2^(b-l)) (bound : b-l<4294967295)
    (same : ∀ q < b, P q ↔ l≤q ∧ word.testBit (q-l)=true) :
    ((range b).filter (fun q => ¬P q)).card=b-ones (b-l) word := by
  have count : ((range b).filter P).card=word.bitIndices.toFinset.card := by
    apply card_bij (fun q _ => q-l)
    · intro q h
      obtain ⟨qb,p⟩ := mem_filter.mp h
      exact List.mem_toFinset.mpr (Nat.mem_bitIndices.mpr ((same q (mem_range.mp qb)).mp p).2)
    · intro i hi j hj eq
      have a := ((same i (mem_range.mp (mem_filter.mp hi).1)).mp (mem_filter.mp hi).2).1
      have c := ((same j (mem_range.mp (mem_filter.mp hj).1)).mp (mem_filter.mp hj).2).1
      omega
    · intro i hi
      have bit := Nat.mem_bitIndices.mp (List.mem_toFinset.mp hi)
      have small : i<b-l := by
        by_contra! no
        have upper : word<2^i := size.trans_le (Nat.pow_le_pow_right (by decide) no)
        simp [Nat.testBit_lt_two_pow upper] at bit
      refine ⟨l+i,mem_filter.mpr ⟨mem_range.mpr (by omega),(same _ (by omega)).mpr ⟨by omega,?_⟩⟩,by omega⟩
      simpa using bit
  rw [List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n:=word)),←ones_eq _ _ size bound] at count
  have sum := (range b).card_filter_add_card_filter_not P
  rw [count,card_range] at sum
  omega
end PrimeFourthUniversal

namespace PrimeFourthUniversal
open Finset PrimeFourthBand PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
open scoped Classical

theorem bounded_count {r b k h K : ℕ} (base : ℕ → ℕ) (at0 : base 0=0) (ss : List Shape)
    (guard : ℕ) (aligned : compatible K base 1 inputs ss=true) (safe : validChain [(guard,0)] ss=true)
    (sel : solo r k h (b+h) K base=true) (opt : (k,h)∈options r)
    (covered : k<(terminal [(guard,0)] ss).length ∧
      b+h≤base k+h+(slot (terminal [(guard,0)] ss) k).1)
    (rlo : 0<r) (small : r<240) (lim : 240*(b+h)+r≤340250525752)
    (above : ∀ q, b≤q → q≤1417710523 → Reach k q) :
    missed r = b+h-ones (b-base k) (answerWord ss k (b-base k)) := by
  have limited : ∀ q < b+h, OMA.S_oeis_a121571.Rep (240*q+r) ↔
      base k+h≤q ∧ (answerWord ss k (b+h-(base k+h))).testBit (q-(base k+h))=true := by
    intro q qb
    exact exclusive base at0 inputs same ss aligned guard safe sel opt covered.1 covered.2 small lim q qb
  have wordFits : answerWord ss k (b+h-(base k+h))<2^(b+h-(base k+h)) := by
    simp only [answerWord,cap_mask,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have tally := count_word (b+h) (base k+h) _ wordFits (by omega) limited
  have subset : ((range (340250525752/240+1)).filter (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧
        ¬OMA.S_oeis_a121571.Rep (240*q+r)))=
      ((range (b+h)).filter (fun q => ¬OMA.S_oeis_a121571.Rep (240*q+r))) := by
    ext q
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨_,max,_,no⟩
      refine ⟨?_,no⟩
      by_contra! out
      exact no (from_reach small max opt (by omega) (above (q-h) (by omega) (by omega)))
    · rintro ⟨low,no⟩
      exact ⟨by omega,by omega,by omega,no⟩
  rw [missed,subset,tally]
  rw [show b+h-(base k+h)=b-base k by omega]

end PrimeFourthUniversal

namespace PrimeFourthUniversal.Compact
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
def sums : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007, 1107161744, 1196818672, 1292227193, 1395729680, 1503467020, 1620062574, 1748486177, 1879379394, 2023159182, 2169626370, 2324382136, 2484855761, 2654201441, 2835942711, 3024130942, 3215606226, 3413784609, 3633131161, 3867502555, 4109669424, 4368008999, 4634732141, 4914411160, 5221412062, 5533154203, 5890079902, 6263105009, 6664165184, 7082787463, 7519542401, 7962470458, 8424310954, 8919010103, 9434247683, 9970656673, 10514265683, 11079910123, 11668253212, 12272103690, 12883821823, 13544372581, 14247802565, 14960052880, 15690192442, 16447795089, 17233628368, 18029044869, 18883814365, 19759087166, 20665803779, 21615754218, 22621899813, 23674767262, 24788303410, 25952232176, 27155063299, 28397763910, 29667589320, 30992994020, 32361265505, 33758686891]
def base (t : ℕ) := sums[t]?.getD 0
def width (k b i j : ℕ) := if j≤k ∧ i+k-j≤132 then b-(base j+(base (i+k-j)-base i)) else 0
def build (k b : ℕ) : List Shape := inputs.zipIdx.map fun (d,i) =>
  (List.range (min (i+1) 75+1)).map fun j =>
    (width k b (i+1) j, if j=0 then 0 else d-(inputs[j-1]?.getD 0))
def guard (k b : ℕ) := b-base k

theorem single {r b k h : ℕ} (at0 : base 0=0)
    (al : compatible 75 base 1 inputs (build k b)=true)
    (v : validChain [(guard k b,0)] (build k b)=true)
    (selection : solo r k h (b+h) 75 base=true) (opt : (k,h)∈options r)
    (fits : k<(terminal [(guard k b,0)] (build k b)).length ∧ b+h≤base k+h+(slot (terminal [(guard k b,0)] (build k b)) k).1)
    (rlo : 0<r) (small : r<240) (lim : 240*(b+h)+r≤340250525752)
    (above : ∀ q, b≤q → q≤1417710523 → Reach k q) :
    missed r=b+h-ones (b-base k) (answerWord (build k b) k (b-base k)) :=
  bounded_count base at0 _ _ al v selection opt fits rlo small lim above
end PrimeFourthUniversal.Compact

namespace PrimeFourthUniversal.Cross
open Finset PrimeFourthCover PrimeFourthRows PrimeFourthChunks PrimeFourthBand PrimeFourthWide PrimeFourthWindows FullCountInput
open scoped Classical
def readWord (k b : ℕ) := field (fastRow (Compact.build k b)) k <<< Compact.base k
def certified (k b : ℕ) : Prop :=
  compatible 75 Compact.base 1 inputs (Compact.build k b)=true ∧
  validChain [(Compact.guard k b,0)] (Compact.build k b)=true ∧ k≤75 ∧
  k<(terminal [(Compact.guard k b,0)] (Compact.build k b)).length ∧
  b≤Compact.base k+(slot (terminal [(Compact.guard k b,0)] (Compact.build k b)) k).1
instance (k b : ℕ) : Decidable (certified k b) := by unfold certified;infer_instance

private theorem read_general (base : ℕ → ℕ) (at0 : base 0=0) (ds : List ℕ) (ss : List Shape) (K guard k b q : ℕ)
    (a : compatible K base 1 ds ss=true) (v : validChain [(guard,0)] ss=true) (size : k≤K)
    (len : k<(terminal [(guard,0)] ss).length) (width : b≤base k+(slot (terminal [(guard,0)] ss) k).1) (low : q<b) :
    (field (fastRow ss) k <<< base k).testBit q=(whole ds.reverse k).testBit q := by
  have e := shifted_bit K base at0 ds ss a guard v (k:=k) (q:=q) (b:=b) (h:=0) size len (by simpa using width) low
  simp only [Nat.shiftLeft_zero,Nat.add_zero,fastRow_eq] at e ⊢
  exact e.symm

theorem read_bit {k b : ℕ} (cert : certified k b) (q : ℕ) (low : q<b) :
    (readWord k b).testBit q=(whole weights k).testBit q := by
  obtain ⟨a,v,size,len,width⟩ := cert
  rw [same]
  exact read_general Compact.base (by decide) inputs (Compact.build k b) 75 (Compact.guard k b) k b q a v size len width low

def both (j k b : ℕ) := capWord (readWord j b ||| readWord k b) b

theorem counted {j k r b : ℕ} (lo : certified j b) (hi : certified k b)
    (o : options r=[(j,0),(k,0)]) (rpos : 0<r) (small : r<240)
    (cap : 240*(b-1)+r≤340250525752) (width : b≤1417710524)
    (tail : ∀ q,b≤q → 240*q+r≤340250525752 → Reach k q) :
    missed r=b-ones b (both j k b) := by
  have bits (q : ℕ) (qb : q<b) : OMA.S_oeis_a121571.Rep (240*q+r) ↔ (both j k b).testBit q=true := by
    rw [option_whole small (by omega),o,both,cap_mask,Nat.testBit_and,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true qb,Bool.and_true,Nat.testBit_or,read_bit lo q qb,read_bit hi q qb,Bool.or_eq_true]
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    constructor
    · rintro ⟨i,s,(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_,hit⟩
      · exact Or.inl (by simpa using hit)
      · exact Or.inr (by simpa using hit)
    · rintro (l|h)
      · exact ⟨j,0,Or.inl ⟨rfl,rfl⟩,by omega,by simpa using l⟩
      · exact ⟨k,0,Or.inr ⟨rfl,rfl⟩,by omega,by simpa using h⟩
  have sz : both j k b<2^b := by
    rw [both,cap_mask,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have tally := count_word (P:=fun q => OMA.S_oeis_a121571.Rep (240*q+r)) b 0 (both j k b)
    (by simpa using sz) (by omega) (fun q qb => by simpa using bits q qb)
  have eq : ((range (340250525752/240+1)).filter (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧
      ¬OMA.S_oeis_a121571.Rep (240*q+r)))=(range b).filter (fun q => ¬OMA.S_oeis_a121571.Rep (240*q+r)) := by
    ext q; simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨_,limit,_,no⟩
      refine ⟨?_,no⟩
      by_contra! high
      exact no (from_reach (k:=k) (h:=0) small limit (by simp [o]) (by omega) (by simpa using tail q high limit))
    · rintro ⟨low,no⟩;exact ⟨by omega,by omega,by omega,no⟩
  unfold missed
  rw [eq];simpa only [Nat.sub_zero] using tally
end PrimeFourthUniversal.Cross

namespace PrimeFourthWindows.SplitCount
open Finset PrimeFourthWide

def bits (x : ℕ) := x.bitIndices.toFinset
theorem mem_bits {x i : ℕ} : i∈bits x ↔ x.testBit i=true := by simp [bits,Nat.mem_bitIndices]
theorem card_bits (x : ℕ) : (bits x).card=x.bitIndices.length :=
  List.toFinset_card_of_nodup Nat.bitIndices_nodup

theorem pop_separate (x y : ℕ) (dis : ∀ i,x.testBit i=true → y.testBit i=false) :
    (x ||| y).bitIndices.length=x.bitIndices.length+y.bitIndices.length := by
  have e : bits (x ||| y)=bits x ∪ bits y := by
    ext i
    simp [mem_bits,Nat.testBit_or]
  have no : Disjoint (bits x) (bits y) := by
    rw [Finset.disjoint_left]
    intro i a b
    have e := dis i (mem_bits.mp a)
    exact Bool.noConfusion (e.symm.trans (mem_bits.mp b))
  rw [←card_bits,←card_bits,←card_bits,e,Finset.card_union_of_disjoint no]

theorem pop_shift (x s : ℕ) : (x <<< s).bitIndices.length=x.bitIndices.length := by
  rw [←card_bits,←card_bits]
  symm
  apply card_bij (fun i _ => s+i)
  · intro i hi
    rw [mem_bits,Nat.testBit_shiftLeft,Nat.add_sub_cancel_left,decide_eq_true (Nat.le_add_right _ _),Bool.true_and]
    exact mem_bits.mp hi
  · intros;omega
  · intro i hi
    rw [mem_bits,Nat.testBit_shiftLeft,Bool.and_eq_true] at hi
    refine ⟨i-s,mem_bits.mpr hi.2,?_⟩
    have := of_decide_eq_true hi.1
    omega

def mask (w : ℕ) := (1 <<< w)-1
theorem mask_bit (w i : ℕ) : (mask w).testBit i=decide (i<w) := by
  simp only [mask,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]

def holesAbove (b s low : ℕ) := (mask (b-s) ^^^ (low >>> s)) &&& mask (b-s)

theorem split_bits (b s low high extra h : ℕ) (late : b≤h) :
    let A:=low &&& mask b
    let D:=holesAbove b s A &&& high
    ((((high <<< s) ||| (extra <<< h) ||| low) &&& mask b).bitIndices.length)=
      A.bitIndices.length+D.bitIndices.length := by
  let A:=low &&& mask b
  let D:=holesAbove b s A &&& high
  change _=A.bitIndices.length+D.bitIndices.length
  have needed (i : ℕ) (seen : s≤ i) : D.testBit (i-s)=
      (decide (i<b) && (!(A.testBit i) && high.testBit (i-s))) := by
    dsimp only [D,holesAbove]
    rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_xor,mask_bit,Nat.testBit_shiftRight,Nat.add_sub_of_le seen]
    have less : (i-s<b-s) ↔ i<b := by omega
    by_cases inside : i<b <;> cases A.testBit i <;> cases high.testBit (i-s) <;> simp [inside,less]
  have eq : (((high <<< s) ||| (extra <<< h) ||| low) &&& mask b)=A ||| (D <<< s) := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,mask_bit]
    by_cases cut : i<b <;> by_cases seen : s≤ i
    · rw [needed i seen]
      have early : ¬h≤ i := by omega
      simp only [A,Nat.testBit_and,mask_bit,decide_eq_true cut,decide_eq_true seen,
        decide_eq_false early,Bool.false_and,Bool.or_false,Bool.and_true,Bool.true_and]
      cases low.testBit i <;> cases high.testBit (i-s) <;> decide
    · have early : ¬h≤ i := by omega
      simp [A,Nat.testBit_and,mask_bit,cut,seen,early]
    · simp [A,Nat.testBit_and,mask_bit,cut,seen,needed i seen]
    · simp [A,Nat.testBit_and,mask_bit,cut,seen]
  have dis (i : ℕ) (lo : A.testBit i=true) : (D <<< s).testBit i=false := by
    rw [Nat.testBit_shiftLeft]
    by_cases seen : s≤ i
    · simp [seen,needed i seen,lo]
    · simp [seen]
  rw [eq,pop_separate _ _ dis,pop_shift]

end PrimeFourthWindows.SplitCount

namespace PrimeFourthUniversal.Cross
open PrimeFourthWindows PrimeFourthChunks PrimeFourthWide

abbrev Block := ℕ×ℕ
def probe (s : ℕ) (v : Block) (i : ℕ) := if i < s then v.1.testBit i else v.2.testBit (i-s)
def move (w d x : ℕ) := if d < w then capWord x (w-d) <<< d else 0
def upperMove (s w d : ℕ) (v : Block) :=
  if s ≤ d then move w (d-s) v.1 else
    unionWord (capWord ((capWord v.1 s) >>> (s-d)) w) (move w d v.2)
def blockStep (s w d : ℕ) (a v : Block) : Block :=
  (unionWord a.1 (move s d v.1),unionWord a.2 (upperMove s w d v))

theorem cap_bit (x w i : ℕ) : (capWord x w).testBit i=(x.testBit i && decide (i < w)) := by
  rw [cap_mask,Nat.testBit_and,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow_sub_one]

theorem move_bit (w d x i : ℕ) (lo : i < w) : (move w d x).testBit i=(decide (d ≤ i) && x.testBit (i-d)) := by
  by_cases small : d < w
  · rw [move,if_pos small,Nat.testBit_shiftLeft,cap_bit]
    by_cases yes : d ≤ i
    · simp [yes,show i-d < w-d by omega]
    · simp [yes]
  · simp [move,small,show ¬d ≤ i by omega]

theorem step_bit (s w d : ℕ) (a v : Block) (i : ℕ) (small : i < s+w) (half : w ≤ s) :
    probe s (blockStep s w d a v) i=(probe s a i || (decide (d ≤ i) && probe s v (i-d))) := by
  by_cases first : i < s
  · have left : i-d < s := by omega
    simp only [probe,if_pos first,if_pos left,blockStep,unionWord_eq,Nat.testBit_or,move_bit _ _ _ _ first]
  · have ix : i-s < w := by omega
    simp only [probe,if_neg first,blockStep,unionWord_eq,Nat.testBit_or]
    congr 1
    unfold upperMove
    by_cases big : s ≤ d
    · rw [if_pos big,move_bit _ _ _ _ ix,if_pos (by omega : i-d < s),show i-s-(d-s)=i-d by omega]
      have same : (d-s ≤ i-s) ↔ d ≤ i := by omega
      simp only [same]
    · rw [if_neg big,unionWord_eq,Nat.testBit_or,cap_bit,Nat.testBit_shiftRight,cap_bit,move_bit _ _ _ _ ix]
      have base : s-d+(i-s)=i-d := by omega
      rw [base]
      by_cases clear : i-d < s
      · simp [clear,ix,show ¬d ≤ i-s by omega,show d ≤ i by omega]
      · simp [clear,ix,show d ≤ i-s by omega,show d ≤ i by omega,show i-s-d=i-d-s by omega]

def table (s w K : ℕ) (ds : List ℕ) : List Block :=
  ds.foldr (fun d old => old.zipWith (blockStep s w d) ((0,0)::old)) ((1,0)::List.replicate K (0,0))
theorem table_size (s w K : ℕ) (ds : List ℕ) : (table s w K ds).length=K+1 := by
  induction ds with
  | nil => simp [table]
  | cons d ds ih => change (List.zipWith _ (table s w K ds) (_::table s w K ds)).length=_;simp [ih]

theorem table_bit {s w K k i : ℕ} (sp : 0 < s) (half : w ≤ s) (small : i < s+w) (size : k ≤ K) (ds : List ℕ) :
    probe s ((table s w K ds)[k]?.getD (0,0)) i=(whole ds k).testBit i := by
  induction ds generalizing k i with
  | nil =>
    cases k with
    | zero =>
      by_cases h : i < s
      · simp [table,whole,probe,h]
      · have z : (1:ℕ).testBit i=false := Bool.eq_false_iff.mpr (fun t => (by omega : i≠0) (Nat.testBit_one_eq_true_iff_self_eq_zero.mp t))
        simp [table,whole,probe,h,z]
    | succ k => simp [table,whole,probe,List.getElem?_replicate,show k < K by omega]
  | cons d ds ih =>
    let old := table s w K ds
    have l : old.length=K+1 := table_size _ _ _ _
    change probe s ((old.zipWith (blockStep s w d) ((0,0)::old))[k]?.getD (0,0)) i=_
    rw [List.getElem?_eq_getElem (by simp [l];omega),Option.getD_some,List.getElem_zipWith]
    rw [step_bit _ _ _ _ _ _ small half]
    have eq (j : ℕ) (hj : j ≤ K) (t : ℕ) (ht : t < s+w) : probe s old[j] t=(whole ds j).testBit t := by
      have e := ih ht hj
      change probe s (old[j]?.getD (0,0)) t=_ at e
      rwa [List.getElem?_eq_getElem (by omega),Option.getD_some] at e
    rw [eq _ size _ small]
    cases k with
    | zero => simp [whole,probe]
    | succ k =>
      simp only [List.getElem_cons_succ,whole,Nat.testBit_or,Nat.testBit_shiftLeft]
      rw [eq _ (by omega) _ (by omega)]
end PrimeFourthUniversal.Cross

namespace PrimeFourthUniversal.Cross
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide PrimeFourthChunks PrimeFourthWindows.SplitCount FullCountInput PrimeFourthBand

theorem cap_fit (x w : ℕ) : capWord x w < 2^w := by
  rw [cap_mask,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

end PrimeFourthUniversal.Cross

namespace PrimeFourthUniversal.Cross.Top
open PrimeFourthWindows
def inject (off w d x : ℕ) :=
  if off ≤ d then move w (d-off) x else capWord (x >>> (off-d)) w

private theorem inject_bit (off w d x i : ℕ) (lo : i < w) :
    (inject off w d x).testBit i=(decide (d ≤ off+i) && x.testBit (off+i-d)) := by
  by_cases up : off ≤ d
  · rw [inject,if_pos up,move_bit _ _ _ _ lo,show i-(d-off)=off+i-d by omega]
    simp only [show d-off ≤ i ↔ d ≤ off+i by omega]
  · simp [inject,up,cap_bit,lo,Nat.testBit_shiftRight,show d ≤ off+i by omega,show off-d+i=off+i-d by omega]
end PrimeFourthUniversal.Cross.Top

namespace PrimeFourthCover.Moving
abbrev Word := ℕ×ℕ
def Mem (v : Word) (q : ℕ) := v.1 ≤ q ∧ q < v.1+v.2
def inside (a b : Word) := decide (a.2=0 ∨ (b.1≤a.1 ∧ a.1+a.2≤b.1+b.2))
def meet (a b : Word) : Word := (max a.1 b.1,min (a.1+a.2) (b.1+b.2)-max a.1 b.1)
def translated (d : ℕ) (a : Word) : Word := (a.1+d,a.2)
def link (d : ℕ) (oldSpace oldWin newSpace newWin : Word) :=
  inside (translated d oldSpace) newSpace &&
  inside (meet (translated d oldSpace) newWin) (translated d oldWin)

private theorem inside_sound {a b : Word} (h : inside a b=true) {q : ℕ} (v : Mem a q) : Mem b q := by
  have test := of_decide_eq_true h
  unfold Mem at *
  omega
private theorem link_sound {d q : ℕ} {a w b v : Word} (h : link d a w b v=true)
    (src : Mem a q) : Mem b (q+d) ∧ (Mem v (q+d) → Mem w q) := by
  obtain ⟨whole,win⟩ := Bool.and_eq_true_iff.mp h
  have in_ : Mem (translated d a) (q+d) := by simp only [Mem,translated] at *;omega
  refine ⟨inside_sound whole in_,fun dst => ?_⟩
  have middle : Mem (meet (translated d a) v) (q+d) := by simp only [Mem,meet,translated] at *;omega
  have pre := inside_sound win middle
  simp only [Mem,translated] at *;omega
end PrimeFourthCover.Moving

namespace PrimeFourthUniversal.Cross.Project
def width (M c r : ℕ) := (c+(M-1)-r)/M
def previous (M d r : ℕ) := (r+M-d%M)%M
def shift (M d r : ℕ) := (d+previous M d r)/M
private theorem split {M d r : ℕ} (pos : 0<M) (rlt : r<M) :
    previous M d r<M ∧ d+previous M d r=M*shift M d r+r := by
  have h:=Nat.mod_lt d pos
  have id:=Nat.mod_add_div d M
  by_cases le : d%M≤r
  · have pre : previous M d r=r-d%M := by
      unfold previous
      rw [show r+M-d%M=(r-d%M)+M by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    have sum : d+previous M d r=r+M*(d/M) := by omega
    have sh : shift M d r=d/M := by simp [shift,sum,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt rlt]
    exact ⟨by omega,by rw [sum,sh,Nat.add_comm]⟩
  · have pre : previous M d r=r+M-d%M := Nat.mod_eq_of_lt (by omega)
    have sum : d+previous M d r=r+M*(d/M+1) := by rw [Nat.mul_add,Nat.mul_one];omega
    have sh : shift M d r=d/M+1 := by simp [shift,sum,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt rlt]
    exact ⟨by omega,by rw [sum,sh,Nat.add_comm]⟩

theorem width_iff {M c r i : ℕ} (pos : 0<M) (rlt : r<M) : i < width M c r ↔ M*i+r<c := by
  change i < (c+(M-1)-r)/M ↔ _
  rw [show i < (c+(M-1)-r)/M ↔ i+1 ≤ (c+(M-1)-r)/M by omega,Nat.le_div_iff_mul_le pos,Nat.add_mul,Nat.one_mul,Nat.mul_comm i M]
  omega
end PrimeFourthUniversal.Cross.Project

namespace PrimeFourthUniversal.Cross.Net
open PrimeFourthWindows PrimeFourthCover.Moving
abbrev Box := ℕ×ℕ
abbrev Layer := List Box
abbrev Edge := ℕ×ℕ×ℕ
abbrev Circuit := List Edge
def select (v : Layer) (j : ℕ) : Box := v[j]?.getD (0,0)
def val (xs : List ℕ) (j : ℕ) := xs[j]?.getD 0
def test (b : Box) (q : ℕ) := decide (b.1≤q ∧ q<b.1+b.2)
def pull (b : Box) (x q : ℕ) := decide (b.1≤q) && x.testBit (q-b.1)
def Enc (state : List ℕ) (raw : ℕ→ℕ→Bool) (space win : Layer) :=
  ∀ j q,(raw j q=true → Mem (select space j) q) ∧
    pull (select win j) (val state j) q=(test (select win j) q && raw j q)
def gate (parent : ℕ→ℕ→Bool) (e : Edge) (q : ℕ) :=
  parent e.1 q || (decide (e.2.2≤q) && parent e.2.1 (q-e.2.2))
def rawNext (cs : Circuit) (parent : ℕ→ℕ→Bool) (j q : ℕ) :=
  (cs[j]?.map (fun e=>gate parent e q)).getD false
def read (target old : Box) (d x : ℕ) := Top.inject target.1 target.2 (old.1+d) x
private theorem source {a b w v : Box} {d q x : ℕ} {f : ℕ→Bool}
    (agree : ∀ i,(f i=true → Mem a i) ∧ pull w x i=(test w i && f i))
    (valid : link d a w b v=true) (inside : Mem v q) :
    (read v w d x).testBit (q-v.1)=(decide (d≤q) && f (q-d)) := by
  have bounds : v.1≤q ∧ q<v.1+v.2 := inside
  rw [read,PrimeFourthUniversal.Cross.Top.inject_bit _ _ _ _ _ (by omega),Nat.add_sub_of_le bounds.1]
  by_cases available : d≤q
  · have id : q-d+d=q := Nat.sub_add_cancel available
    have eq : (decide (w.1+d≤q) && x.testBit (q-(w.1+d)))=pull w x (q-d) := by
      simp only [pull,show w.1≤q-d ↔ w.1+d≤q by omega,show q-(w.1+d)=q-d-w.1 by omega]
    rw [eq,(agree _).2,decide_eq_true available,Bool.true_and]
    cases h : f (q-d)
    · simp
    · have hit:=((PrimeFourthCover.Moving.link_sound valid ((agree _).1 h)).2 (by rw [id];exact inside))
      simp [test,show w.1≤q-d ∧ q-d<w.1+w.2 from hit]
  · simp [available,show ¬w.1+d≤q by omega]

def hull (a b : Box) : Box :=
  if a.2=0 then b else if b.2=0 then a else (min a.1 b.1,max (a.1+a.2) (b.1+b.2)-min a.1 b.1)
def backShift (d : ℕ) (w : Box) : Box := (w.1-d,w.1+w.2-d-(w.1-d))
def circuit (K M d : ℕ) : Circuit :=
  let size:=(K+1)*M
  (List.range size).map fun x =>
    (x,if x/M=0 then size else (x/M-1)*M+Project.previous M d (x%M),Project.shift M d (x%M))
def root : Layer := [(0,1)]
end PrimeFourthUniversal.Cross.Net

namespace PrimeFourthUniversal.Cross.Net
open PrimeFourthChunks PrimeFourthCover.Moving
def model (K M : ℕ) (ds : List ℕ) (j q : ℕ) :=
  if j<(K+1)*M then (whole ds (j/M)).testBit (M*q+j%M) else false

private theorem shift_bit {M d r : ℕ} (mp : 0<M) (rp : r<M) (y i : ℕ) :
    (y <<< d).testBit (M*i+r)=
      (decide (Project.shift M d r ≤ i) && y.testBit (M*(i-Project.shift M d r)+Project.previous M d r)) := by
  obtain ⟨lt_,eq⟩:=PrimeFourthUniversal.Cross.Project.split (d:=d) mp rp
  rw [Nat.testBit_shiftLeft]
  by_cases fits : Project.shift M d r ≤ i
  · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le fits
    have mul : M*i=M*Project.shift M d r+M*z := by rw [hz,Nat.mul_add]
    simp [fits,show d≤M*i+r by omega,show i-Project.shift M d r=z by omega,show M*i+r-d=M*z+Project.previous M d r by omega]
  · have lower : i+1 ≤ Project.shift M d r := by omega
    have mul:=Nat.mul_le_mul_left M lower
    rw [Nat.mul_add,Nat.mul_one] at mul
    simp [fits,show ¬d≤M*i+r by omega]

theorem circuit_model (K M d : ℕ) (mp : 0<M) (ds : List ℕ) :
    rawNext (circuit K M d) (model K M ds)=model K M (d::ds) := by
  funext x i
  let n:=(K+1)*M
  by_cases in_ : x<n
  · have valid : x<(K+1)*M := in_
    have hr : x%M<M := Nat.mod_lt _ mp
    let j:=x/M
    let r:=x%M
    have jl : j<K+1 := (Nat.div_lt_iff_lt_mul mp).mpr in_
    have pre:= (PrimeFourthUniversal.Cross.Project.split (d:=d) mp hr).1
    change Project.previous M d r<M at pre
    have at_ : (circuit K M d)[x]?=some (x,if j=0 then n else (j-1)*M+Project.previous M d r,Project.shift M d r) := by
      simp [circuit,List.getElem?_range,in_,n,j,r] at *
    simp only [rawNext,at_,Option.map_some,Option.getD_some,gate]
    change (model K M ds x i || (decide (Project.shift M d r ≤ i) && model K M ds _ (i-Project.shift M d r)))=_
    by_cases z : j=0
    · simp only [if_pos z,model,if_pos valid,show ¬n<(K+1)*M by exact Nat.lt_irrefl _,if_false,Bool.and_false,Bool.or_false]
      change (whole ds j).testBit (M*i+r)=(whole (d::ds) j).testBit (M*i+r)
      rw [z];rfl
    · let u:=(j-1)*M+Project.previous M d r
      have ch : u<n := by
        change (j-1)*M+Project.previous M d r<(K+1)*M
        have ord:=Nat.mul_le_mul_right M (show j≤K+1 by omega)
        have id : (j-1)*M+M=j*M := by rw [←Nat.succ_mul,show (j-1).succ=j from Nat.sub_add_cancel (Nat.pos_of_ne_zero z)]
        omega
      have div : u/M=j-1 := by dsimp [u];rw [Nat.add_comm,Nat.mul_comm (j-1),Nat.add_mul_div_left _ _ mp,Nat.div_eq_of_lt pre,Nat.zero_add]
      have mod : u%M=Project.previous M d r := by simp [u,Nat.add_mod,Nat.mod_eq_of_lt pre]
      rw [if_neg z]
      change (model K M ds x i || (decide (Project.shift M d r ≤ i) && model K M ds u (i-Project.shift M d r)))=model K M (d::ds) x i
      have cu : u<(K+1)*M := ch
      simp only [model,if_pos valid,if_pos cu,div,mod]
      change ((whole ds j).testBit (M*i+r) || decide (Project.shift M d r ≤ i) && (whole ds (j-1)).testBit (M*(i-Project.shift M d r)+Project.previous M d r))=
        (whole (d::ds) j).testBit (M*i+r)
      generalize h : j=t at *
      cases t with
      | zero => contradiction
      | succ t =>
        simp only [whole,Nat.add_one_sub_one,Nat.testBit_or]
        rw [shift_bit (d:=d) (r:=r) mp hr]
  · have off : (circuit K M d)[x]?=none := List.getElem?_eq_none (by simp [circuit];omega)
    simp [rawNext,off,model,in_,n] at *

theorem initial (K M : ℕ) (mp : 0<M) : Enc [1] (model K M []) root root := by
  have eq (x q : ℕ) : model K M [] x q=decide (x=0 ∧ q=0) := by
    apply Bool.eq_iff_iff.mpr
    by_cases valid : x<(K+1)*M
    · simp only [model,if_pos valid,whole,decide_eq_true_eq]
      by_cases zero : x/M=0
      · simp only [if_pos zero,Nat.testBit_one_eq_true_iff_self_eq_zero]
        have rep:=Nat.div_add_mod x M
        have nz:=Nat.ne_of_gt mp
        simp [zero] at rep
        constructor
        · intro e
          have mq : M*q=0 := by omega
          have qq:= (Nat.mul_eq_zero.mp mq).resolve_left nz
          exact ⟨by omega,qq⟩
        · rintro ⟨rfl,rfl⟩;simp
      · simp only [if_neg zero,Nat.zero_testBit,Bool.false_eq_true,false_iff,not_and]
        intro h;subst x;simp at zero
    · have x0 : x≠0 := by intro bad;subst x;exact valid (Nat.mul_pos (Nat.succ_pos _) mp)
      simp [model,valid,x0]
  intro j q
  rw [eq]
  cases j with
  | zero =>
    cases q with
    | zero => simp [select,root,Mem,pull,test,val]
    | succ q => simp [select,root,Mem,pull,test,val];apply Bool.eq_false_iff.mpr; simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
  | succ j => simp [select,root,Mem,pull,test,val]
end PrimeFourthUniversal.Cross.Net

namespace PrimeFourthUniversal.Cross.Net
private theorem floor_eq {M L t : ℕ} (mp : 0<M) (lt_ : t<M) :
    Project.width M L ((L+t)%M)=(L+t)/M := by
  let r:=(L+t)%M
  let a:=(L+t)/M
  have rp : r<M := Nat.mod_lt _ mp
  have decomp : r+M*a=L+t := Nat.mod_add_div _ _
  change Project.width M L r=a
  apply le_antisymm
  · by_contra! ne
    have z:=(Project.width_iff mp rp).mp ne
    omega
  · by_contra! ne
    have z : ¬M*(Project.width M L r)+r<L := by
      intro bad;exact Nat.lt_irrefl _ ((Project.width_iff mp rp).mpr bad)
    have e:=Nat.mul_le_mul_left M (show Project.width M L r+1≤a by exact ne)
    rw [Nat.mul_add,Nat.mul_one] at e
    omega
end PrimeFourthUniversal.Cross.Net

namespace PrimeFourthUniversal.Cross.Net.Segment
open PrimeFourthWindows PrimeFourthChunks PrimeFourthWide
def Describes (K M L R r w : ℕ) := ∀ i,w.testBit i =
    (decide (i<Project.width M R r-Project.width M L r) &&
    (whole FullCountInput.inputs.reverse K).testBit (M*(Project.width M L r+i)+r))

theorem fits {K M L R r w : ℕ} (s : Describes K M L R r w) : w < 2^(Project.width M R r-Project.width M L r) := by
  have eq : capWord w (Project.width M R r-Project.width M L r)=w := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases inside : i<Project.width M R r-Project.width M L r
    · simp [cap_bit,inside]
    · simp [cap_bit,inside,s i]
  rw [←eq]
  exact cap_fit _ _
end PrimeFourthUniversal.Cross.Net.Segment

namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthChunks PrimeFourthCover.Moving

def support (K d : ℕ) (s : Layer) : Layer :=
  let a:=s.toArray
  (List.range (K+1)).map fun j=>
    if j=0 then (a[j]?.getD (0,0)) else hull (a[j]?.getD (0,0)) (translated d (a[j-1]?.getD (0,0)))

def Bounds (K : ℕ) (ds : List ℕ) (s : Layer) :=
  ∀ j ≤ K,∀ q,(whole ds j).testBit q=true → Mem (select s j) q

private theorem in_hull {a b : Box} {i : ℕ} (h : Mem a i ∨ Mem b i) : Mem (hull a b) i := by
  by_cases za : a.2=0
  · rw [hull,if_pos za]
    rcases h with h|h
    · unfold Mem at h;omega
    · exact h
  by_cases zb : b.2=0
  · rw [hull,if_neg za,if_pos zb]
    rcases h with h|h
    · exact h
    · unfold Mem at h;omega
  · rw [hull,if_neg za,if_neg zb]
    change min a.1 b.1 ≤ i ∧ i < min a.1 b.1+(max (a.1+a.2) (b.1+b.2)-min a.1 b.1)
    unfold Mem at h;omega

theorem root_bound (K : ℕ) : Bounds K [] root := by
  intro j _ q h
  cases j with
  | zero=>simp [whole,Nat.testBit_one_eq_true_iff_self_eq_zero] at h;subst q;change 0 ≤ 0 ∧ 0 < 1;decide
  | succ j=>simp [whole] at h

theorem progress {K : ℕ} {ds : List ℕ} {s : Layer} (d : ℕ) (bound : Bounds K ds s) : Bounds K (d::ds) (support K d s) := by
  intro j hj q h
  have member : j < K+1 := by omega
  simp only [select,support,List.getElem?_map,List.getElem?_range,member,decide_true,Option.map_some,Option.getD_some,
    List.getElem?_toArray,if_pos] 
  cases j with
  | zero=>
    simpa [select] using bound 0 (by omega) q h
  | succ j=>
    simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
    apply in_hull
    simp only [whole,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with left|⟨lo,right⟩
    · exact Or.inl (bound _ hj q left)
    · have z:=bound j (by omega) (q-d) right
      right
      change (select s j).1+d ≤ q ∧ q < (select s j).1+d+(select s j).2
      unfold Mem at z
      omega

def projection (M r : ℕ) (s : Box) : Box :=
  (Project.width M s.1 r,Project.width M (s.1+s.2) r-Project.width M s.1 r)

theorem project_bound {M r q : ℕ} {s : Box} (mp : 0 < M) (rp : r < M) (h : Mem s (M*q+r)) :
    Mem (projection M r s) q := by
  have top := (Project.width_iff mp rp).mpr h.2
  have bot : Project.width M s.1 r ≤ q := by
    by_contra! low
    exact (not_lt_of_ge h.1) ((Project.width_iff mp rp).mp low)
  unfold Mem projection
  omega
end PrimeFourthUniversal.Cross.Net.Local

namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthCover.Moving PrimeFourthChunks PrimeFourthWindows

abbrev Meta := ℕ×Box
abbrev Item := Meta×ℕ
abbrev Note := Meta×ℕ×ℕ
def absent : Item := ((0,(0,0)),0)
def metaBox (M : ℕ) (s : Layer) (x : ℕ) : Box := projection M (x%M) (select s (x/M))
def Reliable (K M : ℕ) (ds : List ℕ) (v : Item) :=
  ∀ q,pull v.1.2 v.2 q=(test v.1.2 q && model K M ds v.1.1 q)
def Good (K M : ℕ) (ds : List ℕ) (st : List Item) := ∀ v∈st,Reliable K M ds v
def pick (st : List Item) (i : ℕ) : Item := ((absent::st).toArray[i]?).getD absent

theorem fallback (K M : ℕ) (ds : List ℕ) : Reliable K M ds absent := by
  intro q;simp [absent,pull,test]
theorem selected {K M : ℕ} {ds : List ℕ} {st : List Item} (h : Good K M ds st) (i : ℕ) :
    Reliable K M ds (pick st i) := by
  unfold pick
  rw [List.getElem?_toArray]
  cases eq : (absent::st)[i]? with
  | none=>exact fallback K M ds
  | some a=>
    have member:=List.mem_of_getElem? eq
    rcases List.mem_cons.mp member with rfl|mem
    · exact fallback K M ds
    · exact h _ mem

def permitted (d : ℕ) (span box target : Box) :=
  inside (meet (translated d span) target) (translated d box)

private theorem subset_self (s : Box) : inside s s=true := by simp [inside]

theorem correct_input {K M : ℕ} {ds : List ℕ} {s : Layer} (mp : 0 < M) (bound : Bounds K ds s)
    {x d : ℕ} {v : Item} (rel : Reliable K M ds v) (id : v.1.2.2=0 ∨ v.1.1=x)
    (empty : v.1.2.2=0 → v.2=0)
    {dst : Box} (pass : permitted d (metaBox M s x) v.1.2 dst=true)
    {q : ℕ} (inside_ : Mem dst q) :
    (read dst v.1.2 d v.2).testBit (q-dst.1) =
      (decide (d≤q) && model K M ds x (q-d)) := by
  apply PrimeFourthUniversal.Cross.Net.source (a:=metaBox M s x) (b:=translated d (metaBox M s x)) _ _ inside_
  · intro i
    constructor
    · intro hit
      by_cases good : x<(K+1)*M
      · have j : x/M≤K := by
          have h:=(Nat.div_lt_iff_lt_mul mp).mpr good
          omega
        apply project_bound mp (Nat.mod_lt _ mp)
        exact bound _ j _ (by simpa [model,good] using hit)
      · simp [model,good] at hit
    · rcases id with zero|fixed
      · simp [pull,test,zero,empty zero]
      · rw [←fixed];exact rel i
  · exact Bool.and_eq_true_iff.mpr ⟨subset_self _,pass⟩

def labelOK (v : Meta) (x : ℕ) := decide (v.2.2=0 ∨ v.1=x)
def edge (K M d x : ℕ) : Edge :=
  (x,if x/M=0 then (K+1)*M else (x/M-1)*M+Project.previous M d (x%M),Project.shift M d (x%M))
theorem at_edge {K M d x : ℕ} (valid : x<(K+1)*M) : (circuit K M d)[x]?=some (edge K M d x) := by
  simp [circuit,edge,List.getElem?_range,valid]
end PrimeFourthUniversal.Cross.Net.Local

namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthCover.Moving PrimeFourthChunks PrimeFourthWindows

private theorem indexed {K M : ℕ} {ds : List ℕ} {v : Item} (h : Reliable K M ds v) (i : ℕ) :
    v.2.testBit i=(decide (i<v.1.2.2) && model K M ds v.1.1 (v.1.2.1+i)) := by
  simpa [pull,test] using h (v.1.2.1+i)
private theorem zero {K M : ℕ} {ds : List ℕ} {v : Item} (h : Reliable K M ds v) (em : v.1.2.2=0) :
    v.2=0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [indexed h,em]

def allowed (K M d : ℕ) (s : Layer) (dest a b : Meta) :=
  let e:=edge K M d dest.1
  decide (dest.1<(K+1)*M) && labelOK a e.1 && labelOK b e.2.1 &&
    permitted 0 (metaBox M s e.1) a.2 dest.2 &&
    permitted e.2.2 (metaBox M s e.2.1) b.2 dest.2

def update (K M d : ℕ) (dst : Meta) (a b : Item) : Item :=
  let e:=edge K M d dst.1
  (dst,capWord (unionWord (read dst.2 a.1.2 0 a.2) (read dst.2 b.1.2 e.2.2 b.2)) dst.2.2)

theorem update_good {K M d : ℕ} {ds : List ℕ} {s : Layer} {dst : Meta} {a b : Item}
    (mp : 0<M) (bound : Bounds K ds s) (ha : Reliable K M ds a) (hb : Reliable K M ds b)
    (ok : allowed K M d s dst a.1 b.1=true) : Reliable K M (d::ds) (update K M d dst a b) := by
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq,labelOK] at ok
  obtain ⟨⟨⟨⟨inside_,la⟩,lb⟩,pa⟩,pb⟩:=ok
  intro q
  let e:=edge K M d dst.1
  have eq:=congrFun (congrFun (circuit_model K M d mp ds) dst.1) q
  simp only [rawNext,at_edge inside_,Option.map_some,Option.getD_some,gate] at eq
  change pull dst.2 (capWord (unionWord (read dst.2 a.1.2 0 a.2) (read dst.2 b.1.2 e.2.2 b.2)) dst.2.2) q=_
  by_cases left : dst.2.1≤q
  · simp only [pull,decide_eq_true left,Bool.true_and,cap_bit,unionWord_eq,Nat.testBit_or]
    by_cases right : q<dst.2.1+dst.2.2
    · have mem : Mem dst.2 q:=⟨left,right⟩
      have l:=correct_input mp bound ha la (zero ha) pa mem
      have r:=correct_input mp bound hb lb (zero hb) pb mem
      simp only [Nat.zero_le,decide_true,Bool.true_and,Nat.sub_zero] at l
      change ( _ && decide (q-dst.2.1<dst.2.2))=(test dst.2 q && model K M (d::ds) dst.1 q)
      rw [l,r,decide_eq_true (show q-dst.2.1<dst.2.2 by omega),Bool.and_true,show test dst.2 q=true from decide_eq_true ⟨left,right⟩,Bool.true_and,←eq]
    · have out : ¬q-dst.2.1<dst.2.2 := by omega
      simp [test,out,right,update]
  · simp [pull,test,left,update]

def previous (st : List Item) := (absent::st).toArray
def valueAt (st : Array Item) (j : ℕ) := st[j]?.getD absent
def execute (K M d : ℕ) (st : List Item) (ops : List Note) :=
  let a:=previous st
  ops.map fun z=>update K M d z.1 (valueAt a z.2.1) (valueAt a z.2.2)

def checkNotes (K M d : ℕ) (s : Layer) (old : List Meta) (ops : List Note) :=
  let a:=(absent.1::old).toArray
  ops.all fun z=>allowed K M d s z.1 (a[z.2.1]?.getD absent.1) (a[z.2.2]?.getD absent.1)

private theorem correspondence (st : List Item) (i : ℕ) :
    (pick st i).1=((absent.1::st.map Prod.fst).toArray[i]?.getD absent.1) := by
  simp only [pick,List.getElem?_toArray]
  rw [←List.map_cons (f:=Prod.fst),List.getElem?_map]
  cases (absent::st)[i]? <;> rfl

theorem new_good {K M d : ℕ} {ds : List ℕ} {s : Layer} {st : List Item} {ops : List Note}
    (mp : 0<M) (bound : Bounds K ds s) (before : Good K M ds st)
    (ok : checkNotes K M d s (st.map Prod.fst) ops=true) : Good K M (d::ds) (execute K M d st ops) := by
  intro v mem
  obtain ⟨z,zm,rfl⟩:=List.mem_map.mp mem
  have ck:=List.all_eq_true.mp ok _ zm
  change allowed K M d s z.1 _ _=true at ck
  rw [←correspondence,←correspondence] at ck
  exact update_good mp bound (selected before _) (selected before _) ck

theorem output_meta (K M d : ℕ) (st : List Item) (ops : List Note) :
    (execute K M d st ops).map Prod.fst=ops.map Prod.fst := by simp [execute,update,List.map_map,Function.comp_def]
end PrimeFourthUniversal.Cross.Net.Local

namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthCover.Moving PrimeFourthChunks
abbrev Round := ℕ×List Note

def start : List Item := [((0,(0,1)),1)]
def eval (K M : ℕ) : List Round → List Item → List Item
  | [],st=>st
  | (d,ops)::ds,st=>eval K M ds (execute K M d st ops)

def audit (K M : ℕ) : List Round → Layer → List Meta → Bool
  | [],_,_=>true
  | (d,ops)::ds,s,old=>checkNotes K M d s old ops && audit K M ds (support K d s) (ops.map Prod.fst)

theorem audit_sound {K M : ℕ} (mp : 0<M) (xs : List Round) {s : Layer} {ds : List ℕ} {st : List Item}
    (h : Bounds K ds s) (g : Good K M ds st) (ok : audit K M xs s (st.map Prod.fst)=true) :
    Good K M ((xs.map Prod.fst).reverse++ds) (eval K M xs st) := by
  induction xs generalizing s ds st with
  | nil=>simpa [eval] using g
  | cons u us ih=>
    obtain ⟨d,ops⟩:=u
    obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp ok
    have rest:=ih (progress d h) (new_good mp h g a) (by rwa [output_meta])
    simpa [eval,List.reverse_cons,List.append_assoc] using rest

private theorem initial_good (K M : ℕ) (mp : 0<M) : Good K M [] start := by
  intro v hv
  simp only [start,List.mem_singleton] at hv
  subst v
  intro q
  exact (initial K M mp 0 q).2

def result (K M : ℕ) (xs : List Round) : Item := (eval K M xs start).headD absent

private theorem final_good {K M : ℕ} (mp : 0<M) (xs : List Round) (ok : audit K M xs root (start.map Prod.fst)=true) :
    Reliable K M (xs.map Prod.fst).reverse (result K M xs) := by
  have all:=audit_sound mp xs (root_bound K) (initial_good K M mp) ok
  rw [List.append_nil] at all
  unfold result
  cases e : eval K M xs start with
  | nil=>exact fallback _ _ _
  | cons a as=>exact all a (by simp [e])

def lastMeta : List Round → Meta
  | []=>((0,(0,1)):Meta)
  | xs=>((xs.getLast?.map Prod.snd).getD []).head?.map Prod.fst |>.getD absent.1

theorem meta_end {K M : ℕ} (xs : List Round) (st : List Item) :
    (eval K M xs st).map Prod.fst =
      (xs.getLast?.map (fun u=>(u.2.map Prod.fst))).getD (st.map Prod.fst) := by
  induction xs generalizing st with
  | nil=>rfl
  | cons u us ih=>
    rcases u with ⟨d,ops⟩
    simp only [eval,ih,output_meta]
    cases us <;> rfl

private theorem head_meta (st : List Item) : (st.headD absent).1=(st.map Prod.fst).headD absent.1 := by cases st <;> rfl

theorem read_result {K M L R r : ℕ} {xs : List Round} (mp : 0<M) (rp : r<M)
    (weights : xs.map Prod.fst=FullCountInput.inputs)
    (ok : audit K M xs root (start.map Prod.fst)=true)
    (tail : ((xs.getLast?.map (fun u=>u.2.map Prod.fst)).getD (start.map Prod.fst)).headD absent.1 =
      (K*M+r,(Project.width M L r,Project.width M R r-Project.width M L r))) :
    Segment.Describes K M L R r (result K M xs).2 := by
  have good:=final_good mp xs ok
  have m : (result K M xs).1=(K*M+r,(Project.width M L r,Project.width M R r-Project.width M L r)) := by
    rw [result,head_meta,meta_end,tail]
  rw [weights] at good
  intro i
  let off:=Project.width M L r
  have e:=good (off+i)
  simp only [m] at e
  have idx : K*M+r < (K+1)*M := by rw [Nat.add_mul,Nat.one_mul];omega
  have dv : (K*M+r)/M=K := by rw [Nat.add_comm,Nat.mul_comm K,Nat.add_mul_div_left _ _ mp,Nat.div_eq_of_lt rp,Nat.zero_add]
  have md : (K*M+r)%M=r := by simp [Nat.add_mod,Nat.mod_eq_of_lt rp]
  simpa [pull,test,off,model,idx,dv,md] using e
end PrimeFourthUniversal.Cross.Net.Local

namespace PrimeFourthUniversal.Cross.Net.Segment
open Finset PrimeFourthWindows PrimeFourthWindows.SplitCount PrimeFourthWide PrimeFourthChunks PrimeFourthBand
open scoped Classical

theorem card_model {w len : ℕ} {P : ℕ→Prop} (fit : w<2^len) (size : len<4294967295)
    (matches_ : ∀ i<len,w.testBit i=true ↔ P i) :
    ((range len).filter P).card=ones len w := by
  have eq : (range len).filter P=bits w := by
    ext i
    rw [Finset.mem_filter,Finset.mem_range,mem_bits]
    constructor
    · rintro ⟨hi,h⟩;exact (matches_ i hi).mpr h
    · intro lit
      have inside_ : i<len := by
        by_contra! out
        have zero:=Nat.testBit_lt_two_pow (fit.trans_le (Nat.pow_le_pow_right (by decide) out))
        rw [zero] at lit
        contradiction
      exact ⟨inside_,(matches_ i inside_).mp lit⟩
  rw [eq,card_bits,ones_eq _ _ fit size]

theorem pair_rep {Q j k r : ℕ} (lt : r<240) (lim : 240*Q+r≤340250525752)
    (opts : options r=[(j,0),(k,0)]) :
    OMA.S_oeis_a121571.Rep (240*Q+r) ↔
      (whole FullCountInput.inputs.reverse j).testBit Q=true ∨ (whole FullCountInput.inputs.reverse k).testBit Q=true := by
  rw [option_whole lt lim,opts,FullCountInput.same]
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  constructor
  · rintro ⟨t,h,(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_,yes⟩
    · exact Or.inl (by simpa using yes)
    · exact Or.inr (by simpa using yes)
  · rintro (yes|yes)
    · exact ⟨j,0,Or.inl ⟨rfl,rfl⟩,by omega,by simpa using yes⟩
    · exact ⟨k,0,Or.inr ⟨rfl,rfl⟩,by omega,by simpa using yes⟩

theorem class_count {L R M t j k r a b len : ℕ} (mp : 0<M) (tr : t<M)
    (sa : Describes j M L R ((L+t)%M) a) (sb : Describes k M L R ((L+t)%M) b)
    (lenEq : Project.width M R ((L+t)%M)-Project.width M L ((L+t)%M)=len)
    (bounds : ∀ i<len,240*(L+(M*i+t))+r≤340250525752) (rp : r<240)
    (opts : options r=[(j,0),(k,0)]) (size : len<4294967295) :
    ((range len).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(L+(M*i+t))+r))).card=ones len (unionWord a b) := by
  have fit : unionWord a b<2^len := by
    rw [unionWord_eq,←lenEq];exact Nat.or_lt_two_pow (fits sa) (fits sb)
  apply card_model fit size
  intro i hi
  have hz:=PrimeFourthUniversal.Cross.Net.floor_eq (L:=L) mp tr
  have value:=Nat.mod_add_div (L+t) M
  have id : M*(Project.width M L ((L+t)%M)+i)+(L+t)%M=L+(M*i+t) := by rw [Nat.mul_add,hz];omega
  rw [unionWord_eq,Nat.testBit_or,sa i,sb i,lenEq,decide_eq_true hi,Bool.true_and,id,Bool.or_eq_true,pair_rep rp (bounds i hi) opts]
  simp

end PrimeFourthUniversal.Cross.Net.Segment

namespace PrimeFourthUniversal.Cross.Net.Local
private def o6q12x0 : List Note := [((0,(0,1)),1,0),((23,(0,1)),0,1)]
private def o6q12x1 : List Note := [((0,(0,1)),1,0),((13,(1,4)),0,0),((14,(1,4)),0,0),((15,(1,4)),0,0),((16,(1,4)),0,0),((17,(1,4)),0,0),((18,(1,4)),0,0),((19,(1,4)),0,0),((20,(1,4)),0,0),((21,(1,4)),0,0),((22,(1,4)),0,1),((23,(0,4)),2,0),((24,(0,4)),0,0),((25,(0,4)),0,0),((32,(5,1)),0,2)]
private def o6q12x2 : List Note := [((0,(0,1)),1,0),((13,(1,9)),2,0),((14,(1,9)),3,0),((15,(1,9)),4,1),((16,(1,8)),5,0),((17,(1,8)),6,0),((18,(1,8)),7,0),((19,(1,8)),8,0),((20,(1,8)),9,0),((21,(1,8)),10,0),((22,(1,8)),11,0),((23,(0,9)),12,0),((24,(0,9)),13,0),((25,(0,9)),14,0),((26,(6,8)),0,13),((28,(6,8)),0,2),((29,(6,8)),0,3),((30,(6,8)),0,4),((31,(6,8)),0,5),((32,(5,9)),15,6),((33,(5,9)),0,7),((34,(5,9)),0,8),((35,(5,9)),0,9),((36,(5,9)),0,10),((37,(5,9)),0,11),((38,(5,8)),0,12),((47,(14,1)),0,15)]
private def o6q12x3 : List Note := [((0,(0,1)),1,0),((13,(1,26)),2,0),((14,(1,26)),3,0),((15,(1,26)),4,0),((16,(1,26)),5,0),((17,(1,26)),6,0),((18,(1,26)),7,0),((19,(1,26)),8,0),((20,(1,26)),9,0),((21,(1,26)),10,0),((22,(1,26)),11,0),((23,(0,27)),12,1),((24,(0,26)),13,0),((25,(0,26)),14,0),((26,(6,30)),15,5),((28,(6,30)),16,7),((29,(6,30)),17,8),((30,(6,30)),18,9),((31,(6,30)),19,10),((32,(5,31)),20,11),((33,(5,31)),21,12),((34,(5,31)),22,13),((35,(5,31)),23,14),((36,(5,31)),24,2),((37,(5,31)),25,3),((38,(5,31)),26,4),((39,(15,26)),0,17),((41,(15,26)),0,19),((42,(15,26)),0,20),((43,(15,26)),0,21),((44,(15,26)),0,22),((45,(15,26)),0,23),((46,(15,26)),0,24),((47,(14,27)),27,25),((48,(14,26)),0,26),((51,(14,26)),0,16)]
private def o6q12x4 : List Note := [((0,(0,1)),1,0),((13,(1,41)),2,0),((14,(1,41)),3,0),((15,(1,41)),4,0),((16,(1,41)),5,0),((17,(1,41)),6,0),((18,(1,41)),7,0),((19,(1,41)),8,0),((20,(1,41)),9,0),((21,(1,41)),10,0),((22,(1,41)),11,0),((23,(0,42)),12,1),((24,(0,41)),13,0),((25,(0,41)),14,0),((26,(6,63)),15,5),((28,(6,63)),16,7),((29,(6,63)),17,8),((30,(6,63)),18,9),((31,(6,63)),19,10),((32,(5,64)),20,11),((33,(5,64)),21,12),((34,(5,63)),22,13),((35,(5,63)),23,14),((36,(5,63)),24,2),((37,(5,63)),25,3),((38,(5,63)),26,4),((39,(15,63)),27,17),((41,(15,63)),28,19),((42,(15,63)),29,20),((43,(15,63)),30,21),((44,(15,63)),31,22),((45,(15,63)),32,23),((46,(15,63)),33,24),((47,(14,64)),34,25),((48,(14,64)),35,26),((51,(14,63)),36,16),((52,(42,41)),0,29),((54,(42,41)),0,31),((55,(42,41)),0,32),((56,(42,41)),0,33),((61,(41,41)),0,36),((64,(41,41)),0,28)]
private def o6q12x5 : List Note := [((0,(0,1)),1,0),((13,(1,89)),2,0),((14,(1,89)),3,0),((15,(1,89)),4,0),((16,(1,89)),5,0),((17,(1,89)),6,0),((18,(1,89)),7,0),((19,(1,89)),8,0),((20,(1,89)),9,0),((21,(1,89)),10,0),((22,(1,89)),11,1),((23,(0,89)),12,0),((24,(0,89)),13,0),((25,(0,89)),14,0),((26,(6,126)),15,6),((28,(6,126)),16,8),((29,(6,126)),17,9),((30,(6,126)),18,10),((31,(6,126)),19,11),((32,(5,127)),20,12),((33,(5,126)),21,13),((34,(5,126)),22,14),((35,(5,126)),23,2),((36,(5,126)),24,3),((37,(5,126)),25,4),((38,(5,126)),26,5),((39,(15,144)),27,18),((41,(15,144)),28,20),((42,(15,144)),29,21),((43,(15,143)),30,22),((44,(15,143)),31,23),((45,(15,143)),32,24),((46,(15,143)),33,25),((47,(14,144)),34,26),((48,(14,144)),35,15),((51,(14,144)),36,17),((52,(42,126)),37,30),((54,(42,126)),38,32),((55,(42,126)),39,33),((56,(42,126)),40,34),((61,(41,126)),41,27),((64,(41,126)),42,29),((65,(84,89)),0,40),((77,(83,89)),0,39)]
private def o6q12x6 : List Note := [((0,(0,1)),1,0),((13,(1,226)),2,0),((14,(1,226)),3,0),((15,(1,226)),4,0),((16,(1,226)),5,0),((17,(1,226)),6,0),((18,(1,226)),7,0),((19,(1,226)),8,0),((20,(1,226)),9,0),((21,(1,226)),10,0),((22,(1,226)),11,1),((23,(0,226)),12,0),((24,(0,226)),13,0),((25,(0,226)),14,0),((26,(6,311)),15,6),((28,(6,311)),16,8),((29,(6,311)),17,9),((30,(6,311)),18,10),((31,(6,311)),19,11),((32,(5,311)),20,12),((33,(5,311)),21,13),((34,(5,311)),22,14),((35,(5,311)),23,2),((36,(5,311)),24,3),((37,(5,311)),25,4),((38,(5,311)),26,5),((39,(15,344)),27,18),((41,(15,344)),28,20),((42,(15,343)),29,21),((43,(15,343)),30,22),((44,(15,343)),31,23),((45,(15,343)),32,24),((46,(15,343)),33,25),((47,(14,344)),34,26),((48,(14,344)),35,15),((51,(14,344)),36,17),((52,(42,343)),37,30),((54,(42,343)),38,32),((55,(42,343)),39,33),((56,(42,343)),40,34),((61,(41,344)),41,27),((64,(41,344)),42,29),((65,(84,311)),43,40),((77,(83,311)),44,39)]
private def o6q12x7 : List Note := [((0,(0,1)),1,0),((13,(1,296)),2,1),((14,(1,295)),3,0),((15,(1,295)),4,0),((16,(1,295)),5,0),((17,(1,295)),6,0),((18,(1,295)),7,0),((19,(1,295)),8,0),((20,(1,295)),9,0),((21,(1,295)),10,0),((22,(1,295)),11,0),((23,(0,296)),12,0),((24,(0,296)),13,0),((25,(0,296)),14,0),((26,(6,517)),15,2),((28,(6,517)),16,4),((29,(6,517)),17,5),((30,(6,517)),18,6),((31,(6,517)),19,7),((32,(5,518)),20,8),((33,(5,518)),21,9),((34,(5,518)),22,10),((35,(5,518)),23,11),((36,(5,517)),24,12),((37,(5,517)),25,13),((38,(5,517)),26,14),((39,(15,598)),27,15),((41,(15,598)),28,16),((42,(15,598)),29,17),((43,(15,598)),30,18),((44,(15,598)),31,19),((45,(15,597)),32,20),((46,(15,597)),33,21),((47,(14,598)),34,22),((48,(14,598)),35,23),((51,(14,598)),36,26),((52,(42,613)),37,27),((54,(42,613)),38,28),((55,(42,612)),39,29),((56,(42,612)),40,30),((61,(41,613)),41,35),((64,(41,613)),42,36),((65,(84,597)),43,37),((77,(83,598)),44,42)]
private def o6q12x8 : List Note := [((0,(0,1)),1,0),((13,(1,600)),2,0),((14,(1,600)),3,0),((15,(1,600)),4,0),((16,(1,600)),5,0),((17,(1,600)),6,0),((18,(1,600)),7,0),((19,(1,600)),8,0),((20,(1,600)),9,0),((21,(1,600)),10,0),((22,(1,600)),11,1),((23,(0,600)),12,0),((24,(0,600)),13,0),((25,(0,600)),14,0),((26,(6,891)),15,6),((28,(6,891)),16,8),((29,(6,891)),17,9),((30,(6,891)),18,10),((31,(6,891)),19,11),((32,(5,892)),20,12),((33,(5,892)),21,13),((34,(5,892)),22,14),((35,(5,892)),23,2),((36,(5,891)),24,3),((37,(5,891)),25,4),((38,(5,891)),26,5),((39,(15,1109)),27,18),((41,(15,1109)),28,20),((42,(15,1109)),29,21),((43,(15,1109)),30,22),((44,(15,1109)),31,23),((45,(15,1108)),32,24),((46,(15,1108)),33,25),((47,(14,1109)),34,26),((48,(14,1109)),35,15),((51,(14,1109)),36,17),((52,(42,1172)),37,30),((54,(42,1171)),38,32),((55,(42,1171)),39,33),((56,(42,1171)),40,34),((61,(41,1172)),41,27),((64,(41,1172)),42,29),((65,(84,1171)),43,40),((77,(83,1171)),44,39)]
private def o6q12x9 : List Note := [((0,(0,1)),1,0),((13,(1,905)),2,0),((14,(1,905)),3,0),((15,(1,905)),4,0),((16,(1,905)),5,0),((17,(1,905)),6,0),((18,(1,905)),7,0),((19,(1,905)),8,0),((20,(1,905)),9,0),((21,(1,905)),10,0),((22,(1,905)),11,1),((23,(0,905)),12,0),((24,(0,905)),13,0),((25,(0,905)),14,0),((26,(6,1501)),15,6),((28,(6,1501)),16,8),((29,(6,1501)),17,9),((30,(6,1501)),18,10),((31,(6,1501)),19,11),((32,(5,1501)),20,12),((33,(5,1501)),21,13),((34,(5,1501)),22,14),((35,(5,1501)),23,2),((36,(5,1501)),24,3),((37,(5,1501)),25,4),((38,(5,1501)),26,5),((39,(15,1788)),27,18),((41,(15,1788)),28,20),((42,(15,1788)),29,21),((43,(15,1788)),30,22),((44,(15,1788)),31,23),((45,(15,1787)),32,24),((46,(15,1787)),33,25),((47,(14,1788)),34,26),((48,(14,1788)),35,15),((51,(14,1788)),36,17),((52,(42,1988)),37,30),((54,(42,1987)),38,32),((55,(42,1987)),39,33),((56,(42,1987)),40,34),((61,(41,1988)),41,27),((64,(41,1988)),42,29),((65,(84,2035)),43,40),((77,(83,2035)),44,39)]
private def o6q12x10 : List Note := [((0,(0,1)),1,0),((13,(1,1095)),2,0),((14,(1,1095)),3,0),((15,(1,1095)),4,0),((16,(1,1095)),5,0),((17,(1,1095)),6,0),((18,(1,1095)),7,0),((19,(1,1095)),8,0),((20,(1,1095)),9,0),((21,(1,1095)),10,0),((22,(1,1095)),11,0),((23,(0,1096)),12,1),((24,(0,1095)),13,0),((25,(0,1095)),14,0),((26,(6,1996)),15,5),((28,(6,1996)),16,7),((29,(6,1996)),17,8),((30,(6,1996)),18,9),((31,(6,1996)),19,10),((32,(5,1997)),20,11),((33,(5,1996)),21,12),((34,(5,1996)),22,13),((35,(5,1996)),23,14),((36,(5,1996)),24,2),((37,(5,1996)),25,3),((38,(5,1996)),26,4),((39,(15,2588)),27,17),((41,(15,2588)),28,19),((42,(15,2587)),29,20),((43,(15,2587)),30,21),((44,(15,2587)),31,22),((45,(15,2587)),32,23),((46,(15,2587)),33,24),((47,(14,2588)),34,25),((48,(14,2588)),35,26),((51,(14,2588)),36,16),((52,(42,2857)),37,29),((54,(42,2857)),38,31),((55,(42,2856)),39,32),((56,(42,2856)),40,33),((61,(41,2857)),41,36),((64,(41,2857)),42,28),((65,(84,3041)),43,39),((77,(83,3041)),44,38)]
private def o6q12x11 : List Note := [((0,(0,1)),1,0),((13,(1,1564)),2,1),((14,(1,1563)),3,0),((15,(1,1563)),4,0),((16,(1,1563)),5,0),((17,(1,1563)),6,0),((18,(1,1563)),7,0),((19,(1,1563)),8,0),((20,(1,1563)),9,0),((21,(1,1563)),10,0),((22,(1,1563)),11,0),((23,(0,1564)),12,0),((24,(0,1564)),13,0),((25,(0,1564)),14,0),((26,(6,2654)),15,2),((28,(6,2654)),16,4),((29,(6,2654)),17,5),((30,(6,2654)),18,6),((31,(6,2654)),19,7),((32,(5,2655)),20,8),((33,(5,2655)),21,9),((34,(5,2655)),22,10),((35,(5,2655)),23,11),((36,(5,2655)),24,12),((37,(5,2654)),25,13),((38,(5,2654)),26,14),((39,(15,3551)),27,15),((41,(15,3551)),28,16),((42,(15,3551)),29,17),((43,(15,3551)),30,18),((44,(15,3551)),31,19),((45,(15,3551)),32,20),((46,(15,3550)),33,21),((47,(14,3551)),34,22),((48,(14,3551)),35,23),((51,(14,3551)),36,26),((52,(42,4125)),37,27),((54,(42,4125)),38,28),((55,(42,4124)),39,29),((56,(42,4124)),40,30),((61,(41,4125)),41,35),((64,(41,4125)),42,36),((65,(84,4379)),43,37),((77,(83,4379)),44,42)]
private def o6q12x12 : List Note := [((0,(0,1)),1,0),((13,(1,2529)),2,1),((14,(1,2528)),3,0),((15,(1,2528)),4,0),((16,(1,2528)),5,0),((17,(1,2528)),6,0),((18,(1,2528)),7,0),((19,(1,2528)),8,0),((20,(1,2528)),9,0),((21,(1,2528)),10,0),((22,(1,2528)),11,0),((23,(0,2529)),12,0),((24,(0,2529)),13,0),((25,(0,2529)),14,0),((26,(6,4088)),15,2),((28,(6,4087)),16,4),((29,(6,4087)),17,5),((30,(6,4087)),18,6),((31,(6,4087)),19,7),((32,(5,4088)),20,8),((33,(5,4088)),21,9),((34,(5,4088)),22,10),((35,(5,4088)),23,11),((36,(5,4088)),24,12),((37,(5,4088)),25,13),((38,(5,4088)),26,14),((39,(15,5174)),27,15),((41,(15,5174)),28,16),((42,(15,5174)),29,17),((43,(15,5174)),30,18),((44,(15,5174)),31,19),((45,(15,5174)),32,20),((46,(15,5174)),33,21),((47,(14,5175)),34,22),((48,(14,5175)),35,23),((51,(14,5174)),36,26),((52,(42,6053)),37,27),((54,(42,6053)),38,28),((55,(42,6053)),39,29),((56,(42,6053)),40,30),((61,(41,6053)),41,35),((64,(41,6053)),42,36),((65,(84,6612)),43,37),((77,(83,6612)),44,42)]
private def o6q12x13 : List Note := [((0,(0,1)),1,0),((13,(1,3883)),2,0),((14,(1,3883)),3,0),((15,(1,3883)),4,0),((16,(1,3883)),5,0),((17,(1,3883)),6,0),((18,(1,3883)),7,0),((19,(1,3883)),8,0),((20,(1,3883)),9,0),((21,(1,3883)),10,0),((22,(1,3883)),11,0),((23,(0,3884)),12,1),((24,(0,3883)),13,0),((25,(0,3883)),14,0),((26,(6,6407)),15,5),((28,(6,6407)),16,7),((29,(6,6407)),17,8),((30,(6,6407)),18,9),((31,(6,6407)),19,10),((32,(5,6408)),20,11),((33,(5,6408)),21,12),((34,(5,6408)),22,13),((35,(5,6408)),23,14),((36,(5,6408)),24,2),((37,(5,6407)),25,3),((38,(5,6407)),26,4),((39,(15,7962)),27,17),((41,(15,7962)),28,19),((42,(15,7962)),29,20),((43,(15,7962)),30,21),((44,(15,7962)),31,22),((45,(15,7962)),32,23),((46,(15,7962)),33,24),((47,(14,7963)),34,25),((48,(14,7963)),35,26),((51,(14,7962)),36,16),((52,(42,9031)),37,29),((54,(42,9031)),38,31),((55,(42,9031)),39,32),((56,(42,9031)),40,33),((61,(41,9031)),41,36),((64,(41,9031)),42,28),((65,(84,9895)),43,39),((77,(83,9895)),44,38)]
private def o6q12x14 : List Note := [((0,(0,1)),1,0),((13,(1,4437)),2,0),((14,(1,4437)),3,0),((15,(1,4437)),4,0),((16,(1,4437)),5,0),((17,(1,4437)),6,0),((18,(1,4437)),7,0),((19,(1,4437)),8,0),((20,(1,4437)),9,0),((21,(1,4437)),10,0),((22,(1,4437)),11,0),((23,(0,4438)),12,1),((24,(0,4437)),13,0),((25,(0,4437)),14,0),((26,(6,8316)),15,5),((28,(6,8316)),16,7),((29,(6,8316)),17,8),((30,(6,8316)),18,9),((31,(6,8316)),19,10),((32,(5,8317)),20,11),((33,(5,8317)),21,12),((34,(5,8316)),22,13),((35,(5,8316)),23,14),((36,(5,8316)),24,2),((37,(5,8316)),25,3),((38,(5,8316)),26,4),((39,(15,10836)),27,17),((41,(15,10836)),28,19),((42,(15,10836)),29,20),((43,(15,10836)),30,21),((44,(15,10836)),31,22),((45,(15,10836)),32,23),((46,(15,10836)),33,24),((47,(14,10836)),34,25),((48,(14,10836)),35,26),((51,(14,10836)),36,16),((52,(42,12373)),37,29),((54,(42,12373)),38,31),((55,(42,12373)),39,32),((56,(42,12373)),40,33),((61,(41,12373)),41,36),((64,(41,12373)),42,28),((65,(84,13427)),43,39),((77,(83,13427)),44,38)]
private def o6q12x15 : List Note := [((0,(0,1)),1,0),((13,(1,6458)),2,0),((14,(1,6458)),3,0),((15,(1,6458)),4,0),((16,(1,6458)),5,0),((17,(1,6458)),6,0),((18,(1,6458)),7,0),((19,(1,6458)),8,0),((20,(1,6458)),9,0),((21,(1,6458)),10,0),((22,(1,6458)),11,1),((23,(0,6458)),12,0),((24,(0,6458)),13,0),((25,(0,6458)),14,0),((26,(6,10891)),15,6),((28,(6,10891)),16,8),((29,(6,10891)),17,9),((30,(6,10891)),18,10),((31,(6,10891)),19,11),((32,(5,10892)),20,12),((33,(5,10891)),21,13),((34,(5,10891)),22,14),((35,(5,10891)),23,2),((36,(5,10891)),24,3),((37,(5,10891)),25,4),((38,(5,10891)),26,5),((39,(15,14766)),27,18),((41,(15,14766)),28,20),((42,(15,14766)),29,21),((43,(15,14765)),30,22),((44,(15,14765)),31,23),((45,(15,14765)),32,24),((46,(15,14765)),33,25),((47,(14,14766)),34,26),((48,(14,14766)),35,15),((51,(14,14766)),36,17),((52,(42,17268)),37,30),((54,(42,17268)),38,32),((55,(42,17268)),39,33),((56,(42,17267)),40,34),((61,(41,17268)),41,27),((64,(41,17268)),42,29),((65,(84,18790)),43,40),((77,(83,18790)),44,39)]
private def o6q12x16 : List Note := [((0,(0,1)),1,0),((13,(1,8144)),2,0),((14,(1,8144)),3,0),((15,(1,8144)),4,0),((16,(1,8144)),5,0),((17,(1,8144)),6,0),((18,(1,8144)),7,0),((19,(1,8144)),8,0),((20,(1,8144)),9,0),((21,(1,8144)),10,0),((22,(1,8144)),11,0),((23,(0,8145)),12,1),((24,(0,8144)),13,0),((25,(0,8144)),14,0),((26,(6,14598)),15,5),((28,(6,14598)),16,7),((29,(6,14598)),17,8),((30,(6,14598)),18,9),((31,(6,14598)),19,10),((32,(5,14599)),20,11),((33,(5,14598)),21,12),((34,(5,14598)),22,13),((35,(5,14598)),23,14),((36,(5,14598)),24,2),((37,(5,14598)),25,3),((38,(5,14598)),26,4),((39,(15,19027)),27,17),((41,(15,19027)),28,19),((42,(15,19027)),29,20),((43,(15,19026)),30,21),((44,(15,19026)),31,22),((45,(15,19026)),32,23),((46,(15,19026)),33,24),((47,(14,19027)),34,25),((48,(14,19027)),35,26),((51,(14,19027)),36,16),((52,(42,22884)),37,29),((54,(42,22883)),38,31),((55,(42,22883)),39,32),((56,(42,22883)),40,33),((61,(41,22884)),41,36),((64,(41,22884)),42,28),((65,(84,25371)),43,39),((77,(83,25371)),44,38)]
private def o6q12x17 : List Note := [((0,(0,1)),1,0),((13,(1,9102)),2,1),((14,(1,9101)),3,0),((15,(1,9101)),4,0),((16,(1,9101)),5,0),((17,(1,9101)),6,0),((18,(1,9101)),7,0),((19,(1,9101)),8,0),((20,(1,9101)),9,0),((21,(1,9101)),10,0),((22,(1,9101)),11,0),((23,(0,9102)),12,0),((24,(0,9102)),13,0),((25,(0,9102)),14,0),((26,(6,17241)),15,2),((28,(6,17241)),16,4),((29,(6,17241)),17,5),((30,(6,17241)),18,6),((31,(6,17241)),19,7),((32,(5,17242)),20,8),((33,(5,17242)),21,9),((34,(5,17242)),22,10),((35,(5,17242)),23,11),((36,(5,17242)),24,12),((37,(5,17241)),25,13),((38,(5,17241)),26,14),((39,(15,23691)),27,15),((41,(15,23691)),28,16),((42,(15,23691)),29,17),((43,(15,23691)),30,18),((44,(15,23691)),31,19),((45,(15,23691)),32,20),((46,(15,23690)),33,21),((47,(14,23691)),34,22),((48,(14,23691)),35,23),((51,(14,23691)),36,26),((52,(42,28102)),37,27),((54,(42,28102)),38,28),((55,(42,28102)),39,29),((56,(42,28101)),40,30),((61,(41,28102)),41,35),((64,(41,28102)),42,36),((65,(84,31944)),43,37),((77,(83,31944)),44,42)]
private def o6q12x18 : List Note := [((0,(0,1)),1,0),((13,(1,12484)),2,1),((14,(1,12483)),3,0),((15,(1,12483)),4,0),((16,(1,12483)),5,0),((17,(1,12483)),6,0),((18,(1,12483)),7,0),((19,(1,12483)),8,0),((20,(1,12483)),9,0),((21,(1,12483)),10,0),((22,(1,12483)),11,0),((23,(0,12484)),12,0),((24,(0,12484)),13,0),((25,(0,12484)),14,0),((26,(6,21581)),15,2),((28,(6,21580)),16,4),((29,(6,21580)),17,5),((30,(6,21580)),18,6),((31,(6,21580)),19,7),((32,(5,21581)),20,8),((33,(5,21581)),21,9),((34,(5,21581)),22,10),((35,(5,21581)),23,11),((36,(5,21581)),24,12),((37,(5,21581)),25,13),((38,(5,21581)),26,14),((39,(15,29716)),27,15),((41,(15,29716)),28,16),((42,(15,29716)),29,17),((43,(15,29716)),30,18),((44,(15,29716)),31,19),((45,(15,29716)),32,20),((46,(15,29716)),33,21),((47,(14,29717)),34,22),((48,(14,29717)),35,23),((51,(14,29716)),36,26),((52,(42,36148)),37,27),((54,(42,36148)),38,28),((55,(42,36148)),39,29),((56,(42,36148)),40,30),((61,(41,36148)),41,35),((64,(41,36148)),42,36),((65,(84,40544)),43,37),((77,(83,40544)),44,42)]
private def o6q12x19 : List Note := [((0,(0,1)),1,0),((13,(1,15211)),2,1),((14,(1,15210)),3,0),((15,(1,15210)),4,0),((16,(1,15210)),5,0),((17,(1,15210)),6,0),((18,(1,15210)),7,0),((19,(1,15210)),8,0),((20,(1,15210)),9,0),((21,(1,15210)),10,0),((22,(1,15210)),11,0),((23,(0,15211)),12,0),((24,(0,15211)),13,0),((25,(0,15211)),14,0),((26,(6,27690)),15,2),((28,(6,27689)),16,4),((29,(6,27689)),17,5),((30,(6,27689)),18,6),((31,(6,27689)),19,7),((32,(5,27690)),20,8),((33,(5,27690)),21,9),((34,(5,27690)),22,10),((35,(5,27690)),23,11),((36,(5,27690)),24,12),((37,(5,27690)),25,13),((38,(5,27690)),26,14),((39,(15,36783)),27,15),((41,(15,36782)),28,16),((42,(15,36782)),29,17),((43,(15,36782)),30,18),((44,(15,36782)),31,19),((45,(15,36782)),32,20),((46,(15,36782)),33,21),((47,(14,36783)),34,22),((48,(14,36783)),35,23),((51,(14,36783)),36,26),((52,(42,44900)),37,27),((54,(42,44900)),38,28),((55,(42,44900)),39,29),((56,(42,44900)),40,30),((61,(41,44901)),41,35),((64,(41,44900)),42,36),((65,(84,51317)),43,37),((77,(83,51317)),44,42)]
private def o6q12x20 : List Note := [((0,(0,1)),1,0),((13,(1,20109)),2,0),((14,(1,20109)),3,0),((15,(1,20109)),4,0),((16,(1,20109)),5,0),((17,(1,20109)),6,0),((18,(1,20109)),7,0),((19,(1,20109)),8,0),((20,(1,20109)),9,0),((21,(1,20109)),10,0),((22,(1,20109)),11,1),((23,(0,20109)),12,0),((24,(0,20109)),13,0),((25,(0,20109)),14,0),((26,(6,35315)),15,6),((28,(6,35315)),16,8),((29,(6,35315)),17,9),((30,(6,35315)),18,10),((31,(6,35315)),19,11),((32,(5,35316)),20,12),((33,(5,35316)),21,13),((34,(5,35316)),22,14),((35,(5,35316)),23,2),((36,(5,35315)),24,3),((37,(5,35315)),25,4),((38,(5,35315)),26,5),((39,(15,47790)),27,18),((41,(15,47790)),28,20),((42,(15,47790)),29,21),((43,(15,47790)),30,22),((44,(15,47790)),31,23),((45,(15,47790)),32,24),((46,(15,47790)),33,25),((47,(14,47791)),34,26),((48,(14,47791)),35,15),((51,(14,47790)),36,17),((52,(42,56865)),37,30),((54,(42,56865)),38,32),((55,(42,56865)),39,33),((56,(42,56865)),40,34),((61,(41,56866)),41,27),((64,(41,56865)),42,29),((65,(84,64968)),43,40),((77,(83,64968)),44,39)]
private def o6q12x21 : List Note := [((0,(0,1)),1,0),((13,(1,28374)),2,0),((14,(1,28374)),3,0),((15,(1,28374)),4,0),((16,(1,28374)),5,0),((17,(1,28374)),6,0),((18,(1,28374)),7,0),((19,(1,28374)),8,0),((20,(1,28374)),9,0),((21,(1,28374)),10,0),((22,(1,28374)),11,0),((23,(0,28375)),12,1),((24,(0,28374)),13,0),((25,(0,28374)),14,0),((26,(6,48479)),15,5),((28,(6,48479)),16,7),((29,(6,48479)),17,8),((30,(6,48479)),18,9),((31,(6,48479)),19,10),((32,(5,48480)),20,11),((33,(5,48479)),21,12),((34,(5,48479)),22,13),((35,(5,48479)),23,14),((36,(5,48479)),24,2),((37,(5,48479)),25,3),((38,(5,48479)),26,4),((39,(15,63681)),27,17),((41,(15,63681)),28,19),((42,(15,63681)),29,20),((43,(15,63681)),30,21),((44,(15,63681)),31,22),((45,(15,63681)),32,23),((46,(15,63680)),33,24),((47,(14,63681)),34,25),((48,(14,63681)),35,26),((51,(14,63681)),36,16),((52,(42,76138)),37,29),((54,(42,76138)),38,31),((55,(42,76138)),39,32),((56,(42,76138)),40,33),((61,(41,76138)),41,36),((64,(41,76138)),42,28),((65,(84,85198)),43,39),((77,(83,85198)),44,38)]
private def o6q12x22 : List Note := [((0,(0,1)),1,0),((13,(1,33352)),2,0),((14,(1,33352)),3,0),((15,(1,33352)),4,0),((16,(1,33352)),5,0),((17,(1,33352)),6,0),((18,(1,33352)),7,0),((19,(1,33352)),8,0),((20,(1,33352)),9,0),((21,(1,33352)),10,0),((22,(1,33352)),11,1),((23,(0,33352)),12,0),((24,(0,33352)),13,0),((25,(0,33352)),14,0),((26,(6,61722)),15,6),((28,(6,61722)),16,8),((29,(6,61722)),17,9),((30,(6,61722)),18,10),((31,(6,61722)),19,11),((32,(5,61723)),20,12),((33,(5,61722)),21,13),((34,(5,61722)),22,14),((35,(5,61722)),23,2),((36,(5,61722)),24,3),((37,(5,61722)),25,4),((38,(5,61722)),26,5),((39,(15,81823)),27,18),((41,(15,81823)),28,20),((42,(15,81822)),29,21),((43,(15,81822)),30,22),((44,(15,81822)),31,23),((45,(15,81822)),32,24),((46,(15,81822)),33,25),((47,(14,81823)),34,26),((48,(14,81823)),35,15),((51,(14,81823)),36,17),((52,(42,97007)),37,30),((54,(42,97007)),38,32),((55,(42,97006)),39,33),((56,(42,97006)),40,34),((61,(41,97007)),41,27),((64,(41,97007)),42,29),((65,(84,109449)),43,40),((77,(83,109449)),44,39)]
private def o6q12x23 : List Note := [((0,(0,1)),1,0),((13,(1,36074)),2,1),((14,(1,36073)),3,0),((15,(1,36073)),4,0),((16,(1,36073)),5,0),((17,(1,36073)),6,0),((18,(1,36073)),7,0),((19,(1,36073)),8,0),((20,(1,36073)),9,0),((21,(1,36073)),10,0),((22,(1,36073)),11,0),((23,(0,36074)),12,0),((24,(0,36074)),13,0),((25,(0,36074)),14,0),((26,(6,69421)),15,2),((28,(6,69421)),16,4),((29,(6,69421)),17,5),((30,(6,69421)),18,6),((31,(6,69421)),19,7),((32,(5,69422)),20,8),((33,(5,69422)),21,9),((34,(5,69422)),22,10),((35,(5,69422)),23,11),((36,(5,69421)),24,12),((37,(5,69421)),25,13),((38,(5,69421)),26,14),((39,(15,97787)),27,15),((41,(15,97787)),28,16),((42,(15,97787)),29,17),((43,(15,97787)),30,18),((44,(15,97787)),31,19),((45,(15,97787)),32,20),((46,(15,97786)),33,21),((47,(14,97787)),34,22),((48,(14,97787)),35,23),((51,(14,97787)),36,26),((52,(42,117870)),37,27),((54,(42,117870)),38,28),((55,(42,117869)),39,29),((56,(42,117869)),40,30),((61,(41,117870)),41,35),((64,(41,117870)),42,36),((65,(84,133039)),43,37),((77,(83,133039)),44,42)]
private def o6q12x24 : List Note := [((0,(0,1)),1,0),((13,(1,42012)),2,0),((14,(1,42012)),3,0),((15,(1,42012)),4,0),((16,(1,42012)),5,0),((17,(1,42012)),6,0),((18,(1,42012)),7,0),((19,(1,42012)),8,0),((20,(1,42012)),9,0),((21,(1,42012)),10,0),((22,(1,42012)),11,1),((23,(0,42012)),12,0),((24,(0,42012)),13,0),((25,(0,42012)),14,0),((26,(6,78081)),15,6),((28,(6,78081)),16,8),((29,(6,78081)),17,9),((30,(6,78081)),18,10),((31,(6,78081)),19,11),((32,(5,78082)),20,12),((33,(5,78082)),21,13),((34,(5,78082)),22,14),((35,(5,78082)),23,2),((36,(5,78081)),24,3),((37,(5,78081)),25,4),((38,(5,78081)),26,5),((39,(15,111425)),27,18),((41,(15,111425)),28,20),((42,(15,111425)),29,21),((43,(15,111425)),30,22),((44,(15,111425)),31,23),((45,(15,111424)),32,24),((46,(15,111424)),33,25),((47,(14,111425)),34,26),((48,(14,111425)),35,15),((51,(14,111425)),36,17),((52,(42,139773)),37,30),((54,(42,139773)),38,32),((55,(42,139772)),39,33),((56,(42,139772)),40,34),((61,(41,139773)),41,27),((64,(41,139773)),42,29),((65,(84,159840)),43,40),((77,(83,159840)),44,39)]
private def o6q12x25 : List Note := [((0,(0,1)),1,0),((13,(1,45243)),2,1),((14,(1,45242)),3,0),((15,(1,45242)),4,0),((16,(1,45242)),5,0),((17,(1,45242)),6,0),((18,(1,45242)),7,0),((19,(1,45242)),8,0),((20,(1,45242)),9,0),((21,(1,45242)),10,0),((22,(1,45242)),11,0),((23,(0,45243)),12,0),((24,(0,45243)),13,0),((25,(0,45243)),14,0),((26,(6,87250)),15,2),((28,(6,87250)),16,4),((29,(6,87250)),17,5),((30,(6,87250)),18,6),((31,(6,87250)),19,7),((32,(5,87251)),20,8),((33,(5,87251)),21,9),((34,(5,87251)),22,10),((35,(5,87251)),23,11),((36,(5,87250)),24,12),((37,(5,87250)),25,13),((38,(5,87250)),26,14),((39,(15,123315)),27,15),((41,(15,123315)),28,16),((42,(15,123315)),29,17),((43,(15,123315)),30,18),((44,(15,123315)),31,19),((45,(15,123315)),32,20),((46,(15,123315)),33,21),((47,(14,123316)),34,22),((48,(14,123316)),35,23),((51,(14,123315)),36,26),((52,(42,156641)),37,27),((54,(42,156641)),38,28),((55,(42,156641)),39,29),((56,(42,156641)),40,30),((61,(41,156641)),41,35),((64,(41,156641)),42,36),((65,(84,184974)),43,37),((77,(83,184974)),44,42)]
private def o6q12x26 : List Note := [((0,(0,1)),1,0),((13,(1,52258)),2,0),((14,(1,52258)),3,0),((15,(1,52258)),4,0),((16,(1,52258)),5,0),((17,(1,52258)),6,0),((18,(1,52258)),7,0),((19,(1,52258)),8,0),((20,(1,52258)),9,0),((21,(1,52258)),10,0),((22,(1,52258)),11,0),((23,(0,52259)),12,1),((24,(0,52258)),13,0),((25,(0,52258)),14,0),((26,(6,97496)),15,5),((28,(6,97496)),16,7),((29,(6,97496)),17,8),((30,(6,97496)),18,9),((31,(6,97496)),19,10),((32,(5,97497)),20,11),((33,(5,97497)),21,12),((34,(5,97497)),22,13),((35,(5,97497)),23,14),((36,(5,97497)),24,2),((37,(5,97496)),25,3),((38,(5,97496)),26,4),((39,(15,139500)),27,17),((41,(15,139500)),28,19),((42,(15,139500)),29,20),((43,(15,139500)),30,21),((44,(15,139500)),31,22),((45,(15,139500)),32,23),((46,(15,139499)),33,24),((47,(14,139500)),34,25),((48,(14,139500)),35,26),((51,(14,139500)),36,16),((52,(42,175547)),37,29),((54,(42,175547)),38,31),((55,(42,175547)),39,32),((56,(42,175547)),40,33),((61,(41,175547)),41,36),((64,(41,175547)),42,28),((65,(84,208858)),43,39),((77,(83,208858)),44,38)]
private def o6q12x27 : List Note := [((0,(0,1)),1,0),((13,(1,83379)),2,0),((14,(1,83379)),3,0),((15,(1,83379)),4,0),((16,(1,83379)),5,0),((17,(1,83379)),6,0),((18,(1,83379)),7,0),((19,(1,83379)),8,0),((20,(1,83379)),9,0),((21,(1,83379)),10,0),((22,(1,83379)),11,1),((23,(0,83379)),12,0),((24,(0,83379)),13,0),((25,(0,83379)),14,0),((26,(6,135633)),15,6),((28,(6,135633)),16,8),((29,(6,135633)),17,9),((30,(6,135633)),18,10),((31,(6,135633)),19,11),((32,(5,135634)),20,12),((33,(5,135633)),21,13),((34,(5,135633)),22,14),((35,(5,135633)),23,2),((36,(5,135633)),24,3),((37,(5,135633)),25,4),((38,(5,135633)),26,5),((39,(15,180867)),27,18),((41,(15,180867)),28,20),((42,(15,180867)),29,21),((43,(15,180867)),30,22),((44,(15,180867)),31,23),((45,(15,180867)),32,24),((46,(15,180866)),33,25),((47,(14,180867)),34,26),((48,(14,180867)),35,15),((51,(14,180867)),36,17),((52,(42,222853)),37,30),((54,(42,222853)),38,32),((55,(42,222852)),39,33),((56,(42,222852)),40,34),((61,(41,222853)),41,27),((64,(41,222853)),42,29),((65,(84,258885)),43,40),((77,(83,258885)),44,39)]
private def o6q12x28 : List Note := [((0,(0,1)),1,0),((13,(1,94391)),2,1),((14,(1,94390)),3,0),((15,(1,94390)),4,0),((16,(1,94390)),5,0),((17,(1,94390)),6,0),((18,(1,94390)),7,0),((19,(1,94390)),8,0),((20,(1,94390)),9,0),((21,(1,94390)),10,0),((22,(1,94390)),11,0),((23,(0,94391)),12,0),((24,(0,94391)),13,0),((25,(0,94391)),14,0),((26,(6,177765)),15,2),((28,(6,177765)),16,4),((29,(6,177765)),17,5),((30,(6,177765)),18,6),((31,(6,177765)),19,7),((32,(5,177766)),20,8),((33,(5,177766)),21,9),((34,(5,177766)),22,10),((35,(5,177766)),23,11),((36,(5,177765)),24,12),((37,(5,177765)),25,13),((38,(5,177765)),26,14),((39,(15,230015)),27,15),((41,(15,230015)),28,16),((42,(15,230015)),29,17),((43,(15,230015)),30,18),((44,(15,230015)),31,19),((45,(15,230015)),32,20),((46,(15,230014)),33,21),((47,(14,230015)),34,22),((48,(14,230015)),35,23),((51,(14,230015)),36,26),((52,(42,275231)),37,27),((54,(42,275231)),38,28),((55,(42,275231)),39,29),((56,(42,275231)),40,30),((61,(41,275231)),41,35),((64,(41,275231)),42,36),((65,(84,317202)),43,37),((77,(83,317202)),44,42)]
private def o6q12x29 : List Note := [((0,(0,1)),1,0),((13,(1,112908)),2,0),((14,(1,112908)),3,0),((15,(1,112908)),4,0),((16,(1,112908)),5,0),((17,(1,112908)),6,0),((18,(1,112908)),7,0),((19,(1,112908)),8,0),((20,(1,112908)),9,0),((21,(1,112908)),10,0),((22,(1,112908)),11,0),((23,(0,112909)),12,1),((24,(0,112908)),13,0),((25,(0,112908)),14,0),((26,(6,207294)),15,5),((28,(6,207294)),16,7),((29,(6,207294)),17,8),((30,(6,207294)),18,9),((31,(6,207294)),19,10),((32,(5,207295)),20,11),((33,(5,207295)),21,12),((34,(5,207295)),22,13),((35,(5,207295)),23,14),((36,(5,207295)),24,2),((37,(5,207294)),25,3),((38,(5,207294)),26,4),((39,(15,290665)),27,17),((41,(15,290665)),28,19),((42,(15,290665)),29,20),((43,(15,290665)),30,21),((44,(15,290665)),31,22),((45,(15,290665)),32,23),((46,(15,290664)),33,24),((47,(14,290665)),34,25),((48,(14,290665)),35,26),((51,(14,290665)),36,16),((52,(42,342897)),37,29),((54,(42,342897)),38,31),((55,(42,342897)),39,32),((56,(42,342896)),40,33),((61,(41,342897)),41,36),((64,(41,342897)),42,28),((65,(84,388098)),43,39),((77,(83,388098)),44,38)]
private def o6q12x30 : List Note := [((0,(0,1)),1,0),((13,(1,119647)),2,0),((14,(1,119647)),3,0),((15,(1,119647)),4,0),((16,(1,119647)),5,0),((17,(1,119647)),6,0),((18,(1,119647)),7,0),((19,(1,119647)),8,0),((20,(1,119647)),9,0),((21,(1,119647)),10,0),((22,(1,119647)),11,0),((23,(0,119648)),12,1),((24,(0,119647)),13,0),((25,(0,119647)),14,0),((26,(6,232551)),15,5),((28,(6,232551)),16,7),((29,(6,232551)),17,8),((30,(6,232551)),18,9),((31,(6,232551)),19,10),((32,(5,232552)),20,11),((33,(5,232552)),21,12),((34,(5,232551)),22,13),((35,(5,232551)),23,14),((36,(5,232551)),24,2),((37,(5,232551)),25,3),((38,(5,232551)),26,4),((39,(15,326933)),27,17),((41,(15,326933)),28,19),((42,(15,326933)),29,20),((43,(15,326933)),30,21),((44,(15,326933)),31,22),((45,(15,326933)),32,23),((46,(15,326933)),33,24),((47,(14,326933)),34,25),((48,(14,326933)),35,26),((51,(14,326933)),36,16),((52,(42,410286)),37,29),((54,(42,410286)),38,31),((55,(42,410286)),39,32),((56,(42,410285)),40,33),((61,(41,410286)),41,36),((64,(41,410286)),42,28),((65,(84,462503)),43,39),((77,(83,462503)),44,38)]
private def o6q12x31 : List Note := [((0,(0,1)),1,0),((13,(1,157975)),2,0),((14,(1,157975)),3,0),((15,(1,157975)),4,0),((16,(1,157975)),5,0),((17,(1,157975)),6,0),((18,(1,157975)),7,0),((19,(1,157975)),8,0),((20,(1,157975)),9,0),((21,(1,157975)),10,0),((22,(1,157975)),11,0),((23,(0,157976)),12,1),((24,(0,157975)),13,0),((25,(0,157975)),14,0),((26,(6,277618)),15,5),((28,(6,277618)),16,7),((29,(6,277618)),17,8),((30,(6,277618)),18,9),((31,(6,277618)),19,10),((32,(5,277619)),20,11),((33,(5,277619)),21,12),((34,(5,277618)),22,13),((35,(5,277618)),23,14),((36,(5,277618)),24,2),((37,(5,277618)),25,3),((38,(5,277618)),26,4),((39,(15,390518)),27,17),((41,(15,390518)),28,19),((42,(15,390518)),29,20),((43,(15,390518)),30,21),((44,(15,390517)),31,22),((45,(15,390517)),32,23),((46,(15,390517)),33,24),((47,(14,390518)),34,25),((48,(14,390518)),35,26),((51,(14,390518)),36,16),((52,(42,484882)),37,29),((54,(42,484882)),38,31),((55,(42,484882)),39,32),((56,(42,484882)),40,33),((61,(41,484882)),41,36),((64,(41,484882)),42,28),((65,(84,568220)),43,39),((77,(83,568220)),44,38)]
private def o6q12x32 : List Note := [((0,(0,1)),1,0),((13,(1,166630)),2,1),((14,(1,166629)),3,0),((15,(1,166629)),4,0),((16,(1,166629)),5,0),((17,(1,166629)),6,0),((18,(1,166629)),7,0),((19,(1,166629)),8,0),((20,(1,166629)),9,0),((21,(1,166629)),10,0),((22,(1,166629)),11,0),((23,(0,166630)),12,0),((24,(0,166630)),13,0),((25,(0,166630)),14,0),((26,(6,324600)),15,2),((28,(6,324600)),16,4),((29,(6,324600)),17,5),((30,(6,324600)),18,6),((31,(6,324600)),19,7),((32,(5,324601)),20,8),((33,(5,324601)),21,9),((34,(5,324601)),22,10),((35,(5,324601)),23,11),((36,(5,324601)),24,12),((37,(5,324600)),25,13),((38,(5,324600)),26,14),((39,(15,444239)),27,15),((41,(15,444239)),28,16),((42,(15,444239)),29,17),((43,(15,444239)),30,18),((44,(15,444239)),31,19),((45,(15,444239)),32,20),((46,(15,444239)),33,21),((47,(14,444239)),34,22),((48,(14,444239)),35,23),((51,(14,444239)),36,26),((52,(42,557121)),37,27),((54,(42,557121)),38,28),((55,(42,557121)),39,29),((56,(42,557121)),40,30),((61,(41,557121)),41,35),((64,(41,557121)),42,36),((65,(84,651470)),43,37),((77,(83,651470)),44,42)]
private def o6q12x33 : List Note := [((0,(0,1)),1,0),((13,(1,194735)),2,1),((14,(1,194734)),3,0),((15,(1,194734)),4,0),((16,(1,194734)),5,0),((17,(1,194734)),6,0),((18,(1,194734)),7,0),((19,(1,194734)),8,0),((20,(1,194734)),9,0),((21,(1,194734)),10,0),((22,(1,194734)),11,0),((23,(0,194735)),12,0),((24,(0,194735)),13,0),((25,(0,194735)),14,0),((26,(6,361360)),15,2),((28,(6,361359)),16,4),((29,(6,361359)),17,5),((30,(6,361359)),18,6),((31,(6,361359)),19,7),((32,(5,361360)),20,8),((33,(5,361360)),21,9),((34,(5,361360)),22,10),((35,(5,361360)),23,11),((36,(5,361360)),24,12),((37,(5,361360)),25,13),((38,(5,361360)),26,14),((39,(15,519326)),27,15),((41,(15,519326)),28,16),((42,(15,519326)),29,17),((43,(15,519326)),30,18),((44,(15,519326)),31,19),((45,(15,519326)),32,20),((46,(15,519326)),33,21),((47,(14,519327)),34,22),((48,(14,519327)),35,23),((51,(14,519326)),36,26),((52,(42,638947)),37,27),((54,(42,638947)),38,28),((55,(42,638947)),39,29),((56,(42,638947)),40,30),((61,(41,638947)),41,35),((64,(41,638947)),42,36),((65,(84,751814)),43,37),((77,(83,751814)),44,42)]
private def o6q12x34 : List Note := [((0,(0,1)),1,0),((13,(1,226253)),2,0),((14,(1,226253)),3,0),((15,(1,226253)),4,0),((16,(1,226253)),5,0),((17,(1,226253)),6,0),((18,(1,226253)),7,0),((19,(1,226253)),8,0),((20,(1,226253)),9,0),((21,(1,226253)),10,0),((22,(1,226253)),11,0),((23,(0,226254)),12,1),((24,(0,226253)),13,0),((25,(0,226253)),14,0),((26,(6,420983)),15,5),((28,(6,420983)),16,7),((29,(6,420983)),17,8),((30,(6,420983)),18,9),((31,(6,420983)),19,10),((32,(5,420984)),20,11),((33,(5,420984)),21,12),((34,(5,420984)),22,13),((35,(5,420984)),23,14),((36,(5,420984)),24,2),((37,(5,420983)),25,3),((38,(5,420983)),26,4),((39,(15,587604)),27,17),((41,(15,587604)),28,19),((42,(15,587604)),29,20),((43,(15,587604)),30,21),((44,(15,587604)),31,22),((45,(15,587604)),32,23),((46,(15,587604)),33,24),((47,(14,587605)),34,25),((48,(14,587605)),35,26),((51,(14,587604)),36,16),((52,(42,745553)),37,29),((54,(42,745553)),38,31),((55,(42,745553)),39,32),((56,(42,745553)),40,33),((61,(41,745553)),41,36),((64,(41,745553)),42,28),((65,(84,865159)),43,39),((77,(83,865159)),44,38)]
private def o6q12x35 : List Note := [((0,(0,1)),1,0),((13,(1,249293)),2,0),((14,(1,249293)),3,0),((15,(1,249293)),4,0),((16,(1,249293)),5,0),((17,(1,249293)),6,0),((18,(1,249293)),7,0),((19,(1,249293)),8,0),((20,(1,249293)),9,0),((21,(1,249293)),10,0),((22,(1,249293)),11,1),((23,(0,249293)),12,0),((24,(0,249293)),13,0),((25,(0,249293)),14,0),((26,(6,475542)),15,6),((28,(6,475542)),16,8),((29,(6,475542)),17,9),((30,(6,475542)),18,10),((31,(6,475542)),19,11),((32,(5,475543)),20,12),((33,(5,475542)),21,13),((34,(5,475542)),22,14),((35,(5,475542)),23,2),((36,(5,475542)),24,3),((37,(5,475542)),25,4),((38,(5,475542)),26,5),((39,(15,670268)),27,18),((41,(15,670268)),28,20),((42,(15,670268)),29,21),((43,(15,670268)),30,22),((44,(15,670268)),31,23),((45,(15,670268)),32,24),((46,(15,670267)),33,25),((47,(14,670268)),34,26),((48,(14,670268)),35,15),((51,(14,670268)),36,17),((52,(42,836871)),37,30),((54,(42,836871)),38,32),((55,(42,836871)),39,33),((56,(42,836871)),40,34),((61,(41,836871)),41,27),((64,(41,836871)),42,29),((65,(84,994805)),43,40),((77,(83,994805)),44,39)]
private def o6q12x36 : List Note := [((0,(0,1)),1,0),((13,(1,287097)),2,0),((14,(1,287097)),3,0),((15,(1,287097)),4,0),((16,(1,287097)),5,0),((17,(1,287097)),6,0),((18,(1,287097)),7,0),((19,(1,287097)),8,0),((20,(1,287097)),9,0),((21,(1,287097)),10,0),((22,(1,287097)),11,0),((23,(0,287098)),12,1),((24,(0,287097)),13,0),((25,(0,287097)),14,0),((26,(6,536386)),15,5),((28,(6,536386)),16,7),((29,(6,536386)),17,8),((30,(6,536386)),18,9),((31,(6,536386)),19,10),((32,(5,536387)),20,11),((33,(5,536386)),21,12),((34,(5,536386)),22,13),((35,(5,536386)),23,14),((36,(5,536386)),24,2),((37,(5,536386)),25,3),((38,(5,536386)),26,4),((39,(15,762631)),27,17),((41,(15,762631)),28,19),((42,(15,762631)),29,20),((43,(15,762630)),30,21),((44,(15,762630)),31,22),((45,(15,762630)),32,23),((46,(15,762630)),33,24),((47,(14,762631)),34,25),((48,(14,762631)),35,26),((51,(14,762631)),36,16),((52,(42,957339)),37,29),((54,(42,957339)),38,31),((55,(42,957339)),39,32),((56,(42,957338)),40,33),((61,(41,957339)),41,36),((64,(41,957339)),42,28),((65,(84,1123927)),43,39),((77,(83,1123927)),44,38)]
private def o6q12x37 : List Note := [((0,(0,1)),1,0),((13,(1,329046)),2,0),((14,(1,329046)),3,0),((15,(1,329046)),4,0),((16,(1,329046)),5,0),((17,(1,329046)),6,0),((18,(1,329046)),7,0),((19,(1,329046)),8,0),((20,(1,329046)),9,0),((21,(1,329046)),10,0),((22,(1,329046)),11,1),((23,(0,329046)),12,0),((24,(0,329046)),13,0),((25,(0,329046)),14,0),((26,(6,616139)),15,6),((28,(6,616139)),16,8),((29,(6,616139)),17,9),((30,(6,616139)),18,10),((31,(6,616139)),19,11),((32,(5,616140)),20,12),((33,(5,616139)),21,13),((34,(5,616139)),22,14),((35,(5,616139)),23,2),((36,(5,616139)),24,3),((37,(5,616139)),25,4),((38,(5,616139)),26,5),((39,(15,865424)),27,18),((41,(15,865424)),28,20),((42,(15,865423)),29,21),((43,(15,865423)),30,22),((44,(15,865423)),31,23),((45,(15,865423)),32,24),((46,(15,865423)),33,25),((47,(14,865424)),34,26),((48,(14,865424)),35,15),((51,(14,865424)),36,17),((52,(42,1091650)),37,30),((54,(42,1091650)),38,32),((55,(42,1091650)),39,33),((56,(42,1091650)),40,34),((61,(41,1091651)),41,27),((64,(41,1091651)),42,29),((65,(84,1286343)),43,40),((77,(83,1286344)),44,39)]
private def o6q12x38 : List Note := [((0,(0,1)),1,0),((13,(1,344001)),2,1),((14,(1,344000)),3,0),((15,(1,344000)),4,0),((16,(1,344000)),5,0),((17,(1,344000)),6,0),((18,(1,344000)),7,0),((19,(1,344000)),8,0),((20,(1,344000)),9,0),((21,(1,344000)),10,0),((22,(1,344000)),11,0),((23,(0,344001)),12,0),((24,(0,344001)),13,0),((25,(0,344001)),14,0),((26,(6,673042)),15,2),((28,(6,673042)),16,4),((29,(6,673042)),17,5),((30,(6,673042)),18,6),((31,(6,673042)),19,7),((32,(5,673043)),20,8),((33,(5,673043)),21,9),((34,(5,673043)),22,10),((35,(5,673043)),23,11),((36,(5,673042)),24,12),((37,(5,673042)),25,13),((38,(5,673042)),26,14),((39,(15,960131)),27,15),((41,(15,960131)),28,16),((42,(15,960131)),29,17),((43,(15,960131)),30,18),((44,(15,960131)),31,19),((45,(15,960131)),32,20),((46,(15,960130)),33,21),((47,(14,960131)),34,22),((48,(14,960131)),35,23),((51,(14,960131)),36,26),((52,(42,1209398)),37,27),((54,(42,1209398)),38,28),((55,(42,1209397)),39,29),((56,(42,1209397)),40,30),((61,(41,1209398)),41,35),((64,(41,1209398)),42,36),((65,(84,1435609)),43,37),((77,(83,1435610)),44,42)]
private def o6q12x39 : List Note := [((0,(0,1)),1,0),((13,(1,426558)),2,0),((14,(1,426558)),3,0),((15,(1,426558)),4,0),((16,(1,426558)),5,0),((17,(1,426558)),6,0),((18,(1,426558)),7,0),((19,(1,426558)),8,0),((20,(1,426558)),9,0),((21,(1,426558)),10,0),((22,(1,426558)),11,0),((23,(0,426559)),12,1),((24,(0,426558)),13,0),((25,(0,426558)),14,0),((26,(6,770554)),15,5),((28,(6,770554)),16,7),((29,(6,770554)),17,8),((30,(6,770554)),18,9),((31,(6,770554)),19,10),((32,(5,770555)),20,11),((33,(5,770555)),21,12),((34,(5,770555)),22,13),((35,(5,770555)),23,14),((36,(5,770555)),24,2),((37,(5,770554)),25,3),((38,(5,770554)),26,4),((39,(15,1099592)),27,17),((41,(15,1099592)),28,19),((42,(15,1099592)),29,20),((43,(15,1099592)),30,21),((44,(15,1099592)),31,22),((45,(15,1099592)),32,23),((46,(15,1099591)),33,24),((47,(14,1099592)),34,25),((48,(14,1099592)),35,26),((51,(14,1099592)),36,16),((52,(42,1386663)),37,29),((54,(42,1386663)),38,31),((55,(42,1386663)),39,32),((56,(42,1386662)),40,33),((61,(41,1386663)),41,36),((64,(41,1386663)),42,28),((65,(84,1635914)),43,39),((77,(83,1635915)),44,38)]
private def o6q12x40 : List Note := [((0,(0,1)),1,0),((13,(1,444707)),2,0),((14,(1,444707)),3,0),((15,(1,444707)),4,0),((16,(1,444707)),5,0),((17,(1,444707)),6,0),((18,(1,444707)),7,0),((19,(1,444707)),8,0),((20,(1,444707)),9,0),((21,(1,444707)),10,0),((22,(1,444707)),11,1),((23,(0,444707)),12,0),((24,(0,444707)),13,0),((25,(0,444707)),14,0),((26,(6,871261)),15,6),((28,(6,871261)),16,8),((29,(6,871261)),17,9),((30,(6,871261)),18,10),((31,(6,871261)),19,11),((32,(5,871262)),20,12),((33,(5,871261)),21,13),((34,(5,871261)),22,14),((35,(5,871261)),23,2),((36,(5,871261)),24,3),((37,(5,871261)),25,4),((38,(5,871261)),26,5),((39,(15,1215253)),27,18),((41,(15,1215253)),28,20),((42,(15,1215253)),29,21),((43,(15,1215253)),30,22),((44,(15,1215253)),31,23),((45,(15,1215253)),32,24),((46,(15,1215252)),33,25),((47,(14,1215253)),34,26),((48,(14,1215253)),35,15),((51,(14,1215253)),36,17),((52,(42,1544273)),37,30),((54,(42,1544273)),38,32),((55,(42,1544272)),39,33),((56,(42,1544272)),40,34),((61,(41,1544273)),41,27),((64,(41,1544273)),42,29),((65,(84,1831328)),43,40),((77,(83,1831329)),44,39)]
private def o6q12x41 : List Note := [((0,(0,1)),1,0),((13,(1,482736)),2,0),((14,(1,482736)),3,0),((15,(1,482736)),4,0),((16,(1,482736)),5,0),((17,(1,482736)),6,0),((18,(1,482736)),7,0),((19,(1,482736)),8,0),((20,(1,482736)),9,0),((21,(1,482736)),10,0),((22,(1,482736)),11,1),((23,(0,482736)),12,0),((24,(0,482736)),13,0),((25,(0,482736)),14,0),((26,(6,927439)),15,6),((28,(6,927439)),16,8),((29,(6,927439)),17,9),((30,(6,927439)),18,10),((31,(6,927439)),19,11),((32,(5,927439)),20,12),((33,(5,927439)),21,13),((34,(5,927439)),22,14),((35,(5,927439)),23,2),((36,(5,927439)),24,3),((37,(5,927439)),25,4),((38,(5,927439)),26,5),((39,(15,1353989)),27,18),((41,(15,1353989)),28,20),((42,(15,1353988)),29,21),((43,(15,1353988)),30,22),((44,(15,1353988)),31,23),((45,(15,1353988)),32,24),((46,(15,1353988)),33,25),((47,(14,1353989)),34,26),((48,(14,1353989)),35,15),((51,(14,1353989)),36,17),((52,(42,1697963)),37,30),((54,(42,1697963)),38,32),((55,(42,1697962)),39,33),((56,(42,1697962)),40,34),((61,(41,1697963)),41,27),((64,(41,1697963)),42,29),((65,(84,2026967)),43,40),((77,(83,2026967)),44,39)]
private def o6q12x42 : List Note := [((0,(0,1)),1,0),((13,(1,502640)),2,0),((14,(1,502640)),3,0),((15,(1,502640)),4,0),((16,(1,502640)),5,0),((17,(1,502640)),6,0),((18,(1,502640)),7,0),((19,(1,502640)),8,0),((20,(1,502640)),9,0),((21,(1,502640)),10,0),((22,(1,502640)),11,0),((23,(0,502641)),12,1),((24,(0,502640)),13,0),((25,(0,502640)),14,0),((26,(6,985372)),15,5),((28,(6,985372)),16,7),((29,(6,985372)),17,8),((30,(6,985372)),18,9),((31,(6,985372)),19,10),((32,(5,985373)),20,11),((33,(5,985372)),21,12),((34,(5,985372)),22,13),((35,(5,985372)),23,14),((36,(5,985372)),24,2),((37,(5,985372)),25,3),((38,(5,985372)),26,4),((39,(15,1430071)),27,17),((41,(15,1430071)),28,19),((42,(15,1430070)),29,20),((43,(15,1430070)),30,21),((44,(15,1430070)),31,22),((45,(15,1430070)),32,23),((46,(15,1430070)),33,24),((47,(14,1430071)),34,25),((48,(14,1430071)),35,26),((51,(14,1430071)),36,16),((52,(42,1856602)),37,29),((54,(42,1856602)),38,31),((55,(42,1856602)),39,32),((56,(42,1856602)),40,33),((61,(41,1856603)),41,36),((64,(41,1856603)),42,28),((65,(84,2200561)),43,39),((77,(83,2200562)),44,38)]
private def o6q12x43 : List Note := [((0,(0,1)),1,0),((13,(1,635294)),2,0),((14,(1,635294)),3,0),((15,(1,635294)),4,0),((16,(1,635294)),5,0),((17,(1,635294)),6,0),((18,(1,635294)),7,0),((19,(1,635294)),8,0),((20,(1,635294)),9,0),((21,(1,635294)),10,0),((22,(1,635294)),11,1),((23,(0,635294)),12,0),((24,(0,635294)),13,0),((25,(0,635294)),14,0),((26,(6,1137930)),15,6),((28,(6,1137930)),16,8),((29,(6,1137930)),17,9),((30,(6,1137930)),18,10),((31,(6,1137930)),19,11),((32,(5,1137931)),20,12),((33,(5,1137930)),21,13),((34,(5,1137930)),22,14),((35,(5,1137930)),23,2),((36,(5,1137930)),24,3),((37,(5,1137930)),25,4),((38,(5,1137930)),26,5),((39,(15,1620658)),27,18),((41,(15,1620658)),28,20),((42,(15,1620657)),29,21),((43,(15,1620657)),30,22),((44,(15,1620657)),31,23),((45,(15,1620657)),32,24),((46,(15,1620657)),33,25),((47,(14,1620658)),34,26),((48,(14,1620658)),35,15),((51,(14,1620658)),36,17),((52,(42,2065338)),37,30),((54,(42,2065338)),38,32),((55,(42,2065338)),39,33),((56,(42,2065338)),40,34),((61,(41,2065339)),41,27),((64,(41,2065338)),42,29),((65,(84,2491855)),43,40),((77,(83,2491855)),44,39)]
private def o6q12x44 : List Note := [((0,(0,1)),1,0),((13,(1,792619)),2,0),((14,(1,792619)),3,0),((15,(1,792619)),4,0),((16,(1,792619)),5,0),((17,(1,792619)),6,0),((18,(1,792619)),7,0),((19,(1,792619)),8,0),((20,(1,792619)),9,0),((21,(1,792619)),10,0),((22,(1,792619)),11,1),((23,(0,792619)),12,0),((24,(0,792619)),13,0),((25,(0,792619)),14,0),((26,(6,1427909)),15,6),((28,(6,1427909)),16,8),((29,(6,1427909)),17,9),((30,(6,1427909)),18,10),((31,(6,1427909)),19,11),((32,(5,1427909)),20,12),((33,(5,1427909)),21,13),((34,(5,1427909)),22,14),((35,(5,1427909)),23,2),((36,(5,1427909)),24,3),((37,(5,1427909)),25,4),((38,(5,1427909)),26,5),((39,(15,1930541)),27,18),((41,(15,1930541)),28,20),((42,(15,1930540)),29,21),((43,(15,1930540)),30,22),((44,(15,1930540)),31,23),((45,(15,1930540)),32,24),((46,(15,1930540)),33,25),((47,(14,1930541)),34,26),((48,(14,1930541)),35,15),((51,(14,1930541)),36,17),((52,(42,2413250)),37,30),((54,(42,2413250)),38,32),((55,(42,2413250)),39,33),((56,(42,2413250)),40,34),((61,(41,2413251)),41,27),((64,(41,2413250)),42,29),((65,(84,2857916)),43,40),((77,(83,2857916)),44,39)]
private def o6q12x45 : List Note := [((0,(0,1)),1,0),((13,(1,851037)),2,0),((14,(1,851037)),3,0),((15,(1,851037)),4,0),((16,(1,851037)),5,0),((17,(1,851037)),6,0),((18,(1,851037)),7,0),((19,(1,851037)),8,0),((20,(1,851037)),9,0),((21,(1,851037)),10,0),((22,(1,851037)),11,0),((23,(0,851038)),12,1),((24,(0,851037)),13,0),((25,(0,851037)),14,0),((26,(6,1643652)),15,5),((28,(6,1643652)),16,7),((29,(6,1643652)),17,8),((30,(6,1643652)),18,9),((31,(6,1643652)),19,10),((32,(5,1643653)),20,11),((33,(5,1643652)),21,12),((34,(5,1643652)),22,13),((35,(5,1643652)),23,14),((36,(5,1643652)),24,2),((37,(5,1643652)),25,3),((38,(5,1643652)),26,4),((39,(15,2278938)),27,17),((41,(15,2278938)),28,19),((42,(15,2278937)),29,20),((43,(15,2278937)),30,21),((44,(15,2278937)),31,22),((45,(15,2278937)),32,23),((46,(15,2278937)),33,24),((47,(14,2278938)),34,25),((48,(14,2278938)),35,26),((51,(14,2278938)),36,16),((52,(42,2781551)),37,29),((54,(42,2781551)),38,31),((55,(42,2781551)),39,32),((56,(42,2781551)),40,33),((61,(41,2781552)),41,36),((64,(41,2781552)),42,28),((65,(84,3264246)),43,39),((77,(83,3264246)),44,38)]
private def o6q12x46 : List Note := [((0,(0,1)),1,0),((13,(1,881429)),2,1),((14,(1,881428)),3,0),((15,(1,881428)),4,0),((16,(1,881428)),5,0),((17,(1,881428)),6,0),((18,(1,881428)),7,0),((19,(1,881428)),8,0),((20,(1,881428)),9,0),((21,(1,881428)),10,0),((22,(1,881428)),11,0),((23,(0,881429)),12,0),((24,(0,881429)),13,0),((25,(0,881429)),14,0),((26,(6,1732461)),15,2),((28,(6,1732461)),16,4),((29,(6,1732461)),17,5),((30,(6,1732461)),18,6),((31,(6,1732461)),19,7),((32,(5,1732462)),20,8),((33,(5,1732462)),21,9),((34,(5,1732462)),22,10),((35,(5,1732462)),23,11),((36,(5,1732462)),24,12),((37,(5,1732461)),25,13),((38,(5,1732461)),26,14),((39,(15,2525072)),27,15),((41,(15,2525072)),28,16),((42,(15,2525072)),29,17),((43,(15,2525072)),30,18),((44,(15,2525072)),31,19),((45,(15,2525072)),32,20),((46,(15,2525071)),33,21),((47,(14,2525072)),34,22),((48,(14,2525072)),35,23),((51,(14,2525072)),36,26),((52,(42,3160340)),37,27),((54,(42,3160340)),38,28),((55,(42,3160339)),39,29),((56,(42,3160339)),40,30),((61,(41,3160340)),41,35),((64,(41,3160340)),42,36),((65,(84,3662938)),43,37),((77,(83,3662939)),44,42)]
private def o6q12x47 : List Note := [((0,(0,1)),1,0),((13,(1,944646)),2,1),((14,(1,944645)),3,0),((15,(1,944645)),4,0),((16,(1,944645)),5,0),((17,(1,944645)),6,0),((18,(1,944645)),7,0),((19,(1,944645)),8,0),((20,(1,944645)),9,0),((21,(1,944645)),10,0),((22,(1,944645)),11,0),((23,(0,944646)),12,0),((24,(0,944646)),13,0),((25,(0,944646)),14,0),((26,(6,1826070)),15,2),((28,(6,1826069)),16,4),((29,(6,1826069)),17,5),((30,(6,1826069)),18,6),((31,(6,1826069)),19,7),((32,(5,1826070)),20,8),((33,(5,1826070)),21,9),((34,(5,1826070)),22,10),((35,(5,1826070)),23,11),((36,(5,1826070)),24,12),((37,(5,1826070)),25,13),((38,(5,1826070)),26,14),((39,(15,2677098)),27,15),((41,(15,2677098)),28,16),((42,(15,2677098)),29,17),((43,(15,2677098)),30,18),((44,(15,2677098)),31,19),((45,(15,2677098)),32,20),((46,(15,2677098)),33,21),((47,(14,2677099)),34,22),((48,(14,2677099)),35,23),((51,(14,2677098)),36,26),((52,(42,3469691)),37,27),((54,(42,3469691)),38,28),((55,(42,3469691)),39,29),((56,(42,3469691)),40,30),((61,(41,3469691)),41,35),((64,(41,3469691)),42,36),((65,(84,4104944)),43,37),((77,(83,4104944)),44,42)]
private def o6q12x48 : List Note := [((0,(0,1)),1,0),((13,(1,1045772)),2,1),((14,(1,1045771)),3,0),((15,(1,1045771)),4,0),((16,(1,1045771)),5,0),((17,(1,1045771)),6,0),((18,(1,1045771)),7,0),((19,(1,1045771)),8,0),((20,(1,1045771)),9,0),((21,(1,1045771)),10,0),((22,(1,1045771)),11,0),((23,(0,1045772)),12,0),((24,(0,1045772)),13,0),((25,(0,1045772)),14,0),((26,(6,1990413)),15,2),((28,(6,1990412)),16,4),((29,(6,1990412)),17,5),((30,(6,1990412)),18,6),((31,(6,1990412)),19,7),((32,(5,1990413)),20,8),((33,(5,1990413)),21,9),((34,(5,1990413)),22,10),((35,(5,1990413)),23,11),((36,(5,1990413)),24,12),((37,(5,1990413)),25,13),((38,(5,1990413)),26,14),((39,(15,2871833)),27,15),((41,(15,2871832)),28,16),((42,(15,2871832)),29,17),((43,(15,2871832)),30,18),((44,(15,2871832)),31,19),((45,(15,2871832)),32,20),((46,(15,2871832)),33,21),((47,(14,2871833)),34,22),((48,(14,2871833)),35,23),((51,(14,2871833)),36,26),((52,(42,3722843)),37,27),((54,(42,3722843)),38,28),((55,(42,3722843)),39,29),((56,(42,3722843)),40,30),((61,(41,3722844)),41,35),((64,(41,3722843)),42,36),((65,(84,4515421)),43,37),((77,(83,4515421)),44,42)]
private def o6q12x49 : List Note := [((0,(0,1)),1,0),((13,(1,1081218)),2,0),((14,(1,1081218)),3,0),((15,(1,1081218)),4,0),((16,(1,1081218)),5,0),((17,(1,1081218)),6,0),((18,(1,1081218)),7,0),((19,(1,1081218)),8,0),((20,(1,1081218)),9,0),((21,(1,1081218)),10,0),((22,(1,1081218)),11,0),((23,(0,1081219)),12,1),((24,(0,1081218)),13,0),((25,(0,1081218)),14,0),((26,(6,2126985)),15,5),((28,(6,2126985)),16,7),((29,(6,2126985)),17,8),((30,(6,2126985)),18,9),((31,(6,2126985)),19,10),((32,(5,2126986)),20,11),((33,(5,2126986)),21,12),((34,(5,2126986)),22,13),((35,(5,2126986)),23,14),((36,(5,2126986)),24,2),((37,(5,2126985)),25,3),((38,(5,2126985)),26,4),((39,(15,3071622)),27,17),((41,(15,3071622)),28,19),((42,(15,3071622)),29,20),((43,(15,3071622)),30,21),((44,(15,3071622)),31,22),((45,(15,3071622)),32,23),((46,(15,3071622)),33,24),((47,(14,3071623)),34,25),((48,(14,3071623)),35,26),((51,(14,3071622)),36,16),((52,(42,3953024)),37,29),((54,(42,3953024)),38,31),((55,(42,3953024)),39,32),((56,(42,3953024)),40,33),((61,(41,3953025)),41,36),((64,(41,3953024)),42,28),((65,(84,4804020)),43,39),((77,(83,4804020)),44,38)]
private def o6q12x50 : List Note := [((0,(0,1)),1,0),((13,(1,1272155)),2,0),((14,(1,1272155)),3,0),((15,(1,1272155)),4,0),((16,(1,1272155)),5,0),((17,(1,1272155)),6,0),((18,(1,1272155)),7,0),((19,(1,1272155)),8,0),((20,(1,1272155)),9,0),((21,(1,1272155)),10,0),((22,(1,1272155)),11,0),((23,(0,1272156)),12,1),((24,(0,1272155)),13,0),((25,(0,1272155)),14,0),((26,(6,2353369)),15,5),((28,(6,2353369)),16,7),((29,(6,2353369)),17,8),((30,(6,2353369)),18,9),((31,(6,2353369)),19,10),((32,(5,2353370)),20,11),((33,(5,2353370)),21,12),((34,(5,2353369)),22,13),((35,(5,2353369)),23,14),((36,(5,2353369)),24,2),((37,(5,2353369)),25,3),((38,(5,2353369)),26,4),((39,(15,3399132)),27,17),((41,(15,3399132)),28,19),((42,(15,3399132)),29,20),((43,(15,3399132)),30,21),((44,(15,3399132)),31,22),((45,(15,3399132)),32,23),((46,(15,3399132)),33,24),((47,(14,3399132)),34,25),((48,(14,3399132)),35,26),((51,(14,3399132)),36,16),((52,(42,4343751)),37,29),((54,(42,4343751)),38,31),((55,(42,4343751)),39,32),((56,(42,4343751)),40,33),((61,(41,4343751)),41,36),((64,(41,4343751)),42,28),((65,(84,5225138)),43,39),((77,(83,5225138)),44,38)]
private def o6q12x51 : List Note := [((0,(0,1)),1,0),((13,(1,1398227)),2,0),((14,(1,1398227)),3,0),((15,(1,1398227)),4,0),((16,(1,1398227)),5,0),((17,(1,1398227)),6,0),((18,(1,1398227)),7,0),((19,(1,1398227)),8,0),((20,(1,1398227)),9,0),((21,(1,1398227)),10,0),((22,(1,1398227)),11,1),((23,(0,1398227)),12,0),((24,(0,1398227)),13,0),((25,(0,1398227)),14,0),((26,(6,2670378)),15,6),((28,(6,2670378)),16,8),((29,(6,2670378)),17,9),((30,(6,2670378)),18,10),((31,(6,2670378)),19,11),((32,(5,2670379)),20,12),((33,(5,2670378)),21,13),((34,(5,2670378)),22,14),((35,(5,2670378)),23,2),((36,(5,2670378)),24,3),((37,(5,2670378)),25,4),((38,(5,2670378)),26,5),((39,(15,3751588)),27,18),((41,(15,3751588)),28,20),((42,(15,3751588)),29,21),((43,(15,3751587)),30,22),((44,(15,3751587)),31,23),((45,(15,3751587)),32,24),((46,(15,3751587)),33,25),((47,(14,3751588)),34,26),((48,(14,3751588)),35,15),((51,(14,3751588)),36,17),((52,(42,4797333)),37,30),((54,(42,4797333)),38,32),((55,(42,4797333)),39,33),((56,(42,4797332)),40,34),((61,(41,4797333)),41,27),((64,(41,4797333)),42,29),((65,(84,5741937)),43,40),((77,(83,5741937)),44,39)]
private def o6q12x52 : List Note := [((0,(0,1)),1,0),((13,(1,1533445)),2,0),((14,(1,1533445)),3,0),((15,(1,1533445)),4,0),((16,(1,1533445)),5,0),((17,(1,1533445)),6,0),((18,(1,1533445)),7,0),((19,(1,1533445)),8,0),((20,(1,1533445)),9,0),((21,(1,1533445)),10,0),((22,(1,1533445)),11,1),((23,(0,1533445)),12,0),((24,(0,1533445)),13,0),((25,(0,1533445)),14,0),((26,(6,2931668)),15,6),((28,(6,2931668)),16,8),((29,(6,2931668)),17,9),((30,(6,2931668)),18,10),((31,(6,2931668)),19,11),((32,(5,2931668)),20,12),((33,(5,2931668)),21,13),((34,(5,2931668)),22,14),((35,(5,2931668)),23,2),((36,(5,2931668)),24,3),((37,(5,2931668)),25,4),((38,(5,2931668)),26,5),((39,(15,4203815)),27,18),((41,(15,4203815)),28,20),((42,(15,4203814)),29,21),((43,(15,4203814)),30,22),((44,(15,4203814)),31,23),((45,(15,4203814)),32,24),((46,(15,4203814)),33,25),((47,(14,4203815)),34,26),((48,(14,4203815)),35,15),((51,(14,4203815)),36,17),((52,(42,5285006)),37,30),((54,(42,5285006)),38,32),((55,(42,5285006)),39,33),((56,(42,5285006)),40,34),((61,(41,5285007)),41,27),((64,(41,5285007)),42,29),((65,(84,6330736)),43,40),((77,(83,6330737)),44,39)]
private def o6q12x53 : List Note := [((0,(0,1)),1,0),((13,(1,1678241)),2,0),((14,(1,1678241)),3,0),((15,(1,1678241)),4,0),((16,(1,1678241)),5,0),((17,(1,1678241)),6,0),((18,(1,1678241)),7,0),((19,(1,1678241)),8,0),((20,(1,1678241)),9,0),((21,(1,1678241)),10,0),((22,(1,1678241)),11,0),((23,(0,1678242)),12,1),((24,(0,1678241)),13,0),((25,(0,1678241)),14,0),((26,(6,3211682)),15,5),((28,(6,3211682)),16,7),((29,(6,3211682)),17,8),((30,(6,3211682)),18,9),((31,(6,3211682)),19,10),((32,(5,3211683)),20,11),((33,(5,3211682)),21,12),((34,(5,3211682)),22,13),((35,(5,3211682)),23,14),((36,(5,3211682)),24,2),((37,(5,3211682)),25,3),((38,(5,3211682)),26,4),((39,(15,4609901)),27,17),((41,(15,4609901)),28,19),((42,(15,4609900)),29,20),((43,(15,4609900)),30,21),((44,(15,4609900)),31,22),((45,(15,4609900)),32,23),((46,(15,4609900)),33,24),((47,(14,4609901)),34,25),((48,(14,4609901)),35,26),((51,(14,4609901)),36,16),((52,(42,5882029)),37,29),((54,(42,5882029)),38,31),((55,(42,5882029)),39,32),((56,(42,5882029)),40,33),((61,(41,5882030)),41,36),((64,(41,5882030)),42,28),((65,(84,6963206)),43,39),((77,(83,6963206)),44,38)]
private def o6q12x54 : List Note := [((0,(0,1)),1,0),((13,(1,1728711)),2,0),((14,(1,1728711)),3,0),((15,(1,1728711)),4,0),((16,(1,1728711)),5,0),((17,(1,1728711)),6,0),((18,(1,1728711)),7,0),((19,(1,1728711)),8,0),((20,(1,1728711)),9,0),((21,(1,1728711)),10,0),((22,(1,1728711)),11,1),((23,(0,1728711)),12,0),((24,(0,1728711)),13,0),((25,(0,1728711)),14,0),((26,(6,3406948)),15,6),((28,(6,3406948)),16,8),((29,(6,3406948)),17,9),((30,(6,3406948)),18,10),((31,(6,3406948)),19,11),((32,(5,3406949)),20,12),((33,(5,3406948)),21,13),((34,(5,3406948)),22,14),((35,(5,3406948)),23,2),((36,(5,3406948)),24,3),((37,(5,3406948)),25,4),((38,(5,3406948)),26,5),((39,(15,4940385)),27,18),((41,(15,4940385)),28,20),((42,(15,4940384)),29,21),((43,(15,4940384)),30,22),((44,(15,4940384)),31,23),((45,(15,4940384)),32,24),((46,(15,4940384)),33,25),((47,(14,4940385)),34,26),((48,(14,4940385)),35,15),((51,(14,4940385)),36,17),((52,(42,6338585)),37,30),((54,(42,6338585)),38,32),((55,(42,6338585)),39,33),((56,(42,6338585)),40,34),((61,(41,6338586)),41,27),((64,(41,6338585)),42,29),((65,(84,7610699)),43,40),((77,(83,7610699)),44,39)]
private def o6q12x55 : List Note := [((0,(0,1)),1,0),((13,(1,1886967)),2,0),((14,(1,1886967)),3,0),((15,(1,1886967)),4,0),((16,(1,1886967)),5,0),((17,(1,1886967)),6,0),((18,(1,1886967)),7,0),((19,(1,1886967)),8,0),((20,(1,1886967)),9,0),((21,(1,1886967)),10,0),((22,(1,1886967)),11,0),((23,(0,1886968)),12,1),((24,(0,1886967)),13,0),((25,(0,1886967)),14,0),((26,(6,3615674)),15,5),((28,(6,3615674)),16,7),((29,(6,3615674)),17,8),((30,(6,3615674)),18,9),((31,(6,3615674)),19,10),((32,(5,3615675)),20,11),((33,(5,3615674)),21,12),((34,(5,3615674)),22,13),((35,(5,3615674)),23,14),((36,(5,3615674)),24,2),((37,(5,3615674)),25,3),((38,(5,3615674)),26,4),((39,(15,5293907)),27,17),((41,(15,5293907)),28,19),((42,(15,5293907)),29,20),((43,(15,5293906)),30,21),((44,(15,5293906)),31,22),((45,(15,5293906)),32,23),((46,(15,5293906)),33,24),((47,(14,5293907)),34,25),((48,(14,5293907)),35,26),((51,(14,5293907)),36,16),((52,(42,6827325)),37,29),((54,(42,6827325)),38,31),((55,(42,6827325)),39,32),((56,(42,6827325)),40,33),((61,(41,6827326)),41,36),((64,(41,6827326)),42,28),((65,(84,8225511)),43,39),((77,(83,8225511)),44,38)]
private def o6q12x56 : List Note := [((0,(0,1)),1,0),((13,(1,1998346)),2,1),((14,(1,1998345)),3,0),((15,(1,1998345)),4,0),((16,(1,1998345)),5,0),((17,(1,1998345)),6,0),((18,(1,1998345)),7,0),((19,(1,1998345)),8,0),((20,(1,1998345)),9,0),((21,(1,1998345)),10,0),((22,(1,1998345)),11,0),((23,(0,1998346)),12,0),((24,(0,1998346)),13,0),((25,(0,1998346)),14,0),((26,(6,3885308)),15,2),((28,(6,3885308)),16,4),((29,(6,3885308)),17,5),((30,(6,3885308)),18,6),((31,(6,3885308)),19,7),((32,(5,3885309)),20,8),((33,(5,3885309)),21,9),((34,(5,3885309)),22,10),((35,(5,3885309)),23,11),((36,(5,3885309)),24,12),((37,(5,3885308)),25,13),((38,(5,3885308)),26,14),((39,(15,5614011)),27,15),((41,(15,5614011)),28,16),((42,(15,5614011)),29,17),((43,(15,5614011)),30,18),((44,(15,5614011)),31,19),((45,(15,5614011)),32,20),((46,(15,5614010)),33,21),((47,(14,5614011)),34,22),((48,(14,5614011)),35,23),((51,(14,5614011)),36,26),((52,(42,7292226)),37,27),((54,(42,7292226)),38,28),((55,(42,7292226)),39,29),((56,(42,7292225)),40,30),((61,(41,7292226)),41,35),((64,(41,7292226)),42,36),((65,(84,8825629)),43,37),((77,(83,8825630)),44,42)]
private def o6q12x57 : List Note := [((0,(0,1)),1,0),((13,(1,2055848)),2,0),((14,(1,2055848)),3,0),((15,(1,2055848)),4,0),((16,(1,2055848)),5,0),((17,(1,2055848)),6,0),((18,(1,2055848)),7,0),((19,(1,2055848)),8,0),((20,(1,2055848)),9,0),((21,(1,2055848)),10,0),((22,(1,2055848)),11,1),((23,(0,2055848)),12,0),((24,(0,2055848)),13,0),((25,(0,2055848)),14,0),((26,(6,4054189)),15,6),((28,(6,4054189)),16,8),((29,(6,4054189)),17,9),((30,(6,4054189)),18,10),((31,(6,4054189)),19,11),((32,(5,4054190)),20,12),((33,(5,4054190)),21,13),((34,(5,4054190)),22,14),((35,(5,4054190)),23,2),((36,(5,4054189)),24,3),((37,(5,4054189)),25,4),((38,(5,4054189)),26,5),((39,(15,5941148)),27,18),((41,(15,5941148)),28,20),((42,(15,5941148)),29,21),((43,(15,5941148)),30,22),((44,(15,5941148)),31,23),((45,(15,5941148)),32,24),((46,(15,5941147)),33,25),((47,(14,5941148)),34,26),((48,(14,5941148)),35,15),((51,(14,5941148)),36,17),((52,(42,7669833)),37,30),((54,(42,7669833)),38,32),((55,(42,7669832)),39,33),((56,(42,7669832)),40,34),((61,(41,7669833)),41,27),((64,(41,7669833)),42,29),((65,(84,9348032)),43,40),((77,(83,9348033)),44,39)]
private def o6q12x58 : List Note := [((0,(0,1)),1,0),((13,(1,2362195)),2,0),((14,(1,2362195)),3,0),((15,(1,2362195)),4,0),((16,(1,2362195)),5,0),((17,(1,2362195)),6,0),((18,(1,2362195)),7,0),((19,(1,2362195)),8,0),((20,(1,2362195)),9,0),((21,(1,2362195)),10,0),((22,(1,2362195)),11,0),((23,(0,2362196)),12,1),((24,(0,2362195)),13,0),((25,(0,2362195)),14,0),((26,(6,4418039)),15,5),((28,(6,4418039)),16,7),((29,(6,4418039)),17,8),((30,(6,4418039)),18,9),((31,(6,4418039)),19,10),((32,(5,4418040)),20,11),((33,(5,4418039)),21,12),((34,(5,4418039)),22,13),((35,(5,4418039)),23,14),((36,(5,4418039)),24,2),((37,(5,4418039)),25,3),((38,(5,4418039)),26,4),((39,(15,6416376)),27,17),((41,(15,6416376)),28,19),((42,(15,6416376)),29,20),((43,(15,6416376)),30,21),((44,(15,6416376)),31,22),((45,(15,6416376)),32,23),((46,(15,6416375)),33,24),((47,(14,6416376)),34,25),((48,(14,6416376)),35,26),((51,(14,6416376)),36,16),((52,(42,8303317)),37,29),((54,(42,8303317)),38,31),((55,(42,8303317)),39,32),((56,(42,8303316)),40,33),((61,(41,8303317)),41,36),((64,(41,8303317)),42,28),((65,(84,10031986)),43,39),((74,(9831770,200300)),0,42),((77,(83,10031987)),44,38)]
private def o6q12x59 : List Note := [((0,(0,1)),1,0),((13,(1,2847075)),2,1),((14,(1,2847074)),3,0),((15,(1,2847074)),4,0),((16,(1,2847074)),5,0),((17,(1,2847074)),6,0),((18,(1,2847074)),7,0),((19,(1,2847074)),8,0),((20,(1,2847074)),9,0),((21,(1,2847074)),10,0),((22,(1,2847074)),11,0),((23,(0,2847075)),12,0),((24,(0,2847075)),13,0),((25,(0,2847075)),14,0),((26,(6,5209265)),15,2),((28,(6,5209265)),16,4),((29,(6,5209265)),17,5),((30,(6,5209265)),18,6),((31,(6,5209265)),19,7),((32,(5,5209266)),20,8),((33,(5,5209266)),21,9),((34,(5,5209266)),22,10),((35,(5,5209266)),23,11),((36,(5,5209266)),24,12),((37,(5,5209265)),25,13),((38,(5,5209265)),26,14),((39,(15,7265105)),27,15),((41,(15,7265105)),28,16),((42,(15,7265105)),29,17),((43,(15,7265105)),30,18),((44,(15,7265105)),31,19),((45,(15,7265105)),32,20),((46,(15,7265104)),33,21),((47,(14,7265105)),34,22),((48,(14,7265105)),35,23),((51,(14,7265105)),36,26),((52,(42,9263424)),37,27),((54,(42,9263424)),38,28),((55,(42,9263424)),39,29),((56,(42,9263424)),40,30),((61,(41,9263424)),41,35),((64,(41,9263424)),42,36),((65,(84,11150350)),43,37),((74,(9831770,1318663)),44,41),((77,(83,11150350)),45,42)]
private def o6q12x60 : List Note := [((0,(0,1)),1,0),((13,(1,2998382)),2,1),((14,(1,2998381)),3,0),((15,(1,2998381)),4,0),((16,(1,2998381)),5,0),((17,(1,2998381)),6,0),((18,(1,2998381)),7,0),((19,(1,2998381)),8,0),((20,(1,2998381)),9,0),((21,(1,2998381)),10,0),((22,(1,2998381)),11,0),((23,(0,2998382)),12,0),((24,(0,2998382)),13,0),((25,(0,2998382)),14,0),((26,(6,5845452)),15,2),((28,(6,5845451)),16,4),((29,(6,5845451)),17,5),((30,(6,5845451)),18,6),((31,(6,5845451)),19,7),((32,(5,5845452)),20,8),((33,(5,5845452)),21,9),((34,(5,5845452)),22,10),((35,(5,5845452)),23,11),((36,(5,5845452)),24,12),((37,(5,5845452)),25,13),((38,(5,5845452)),26,14),((39,(15,8207638)),27,15),((41,(15,8207638)),28,16),((42,(15,8207638)),29,17),((43,(15,8207638)),30,18),((44,(15,8207638)),31,19),((45,(15,8207638)),32,20),((46,(15,8207638)),33,21),((47,(14,8207639)),34,22),((48,(14,8207639)),35,23),((51,(14,8207638)),36,26),((52,(42,10263460)),37,27),((54,(42,10263460)),38,28),((55,(42,10263460)),39,29),((56,(42,10263460)),40,30),((61,(41,10263460)),41,35),((64,(41,10263460)),42,36),((65,(84,12261764)),43,37),((74,(9831770,2430077)),44,41),((77,(83,12261764)),45,42)]
private def o6q12x61 : List Note := [((0,(0,1)),1,0),((13,(1,3076258)),2,1),((14,(1,3076257)),3,0),((15,(1,3076257)),4,0),((16,(1,3076257)),5,0),((17,(1,3076257)),6,0),((18,(1,3076257)),7,0),((19,(1,3076257)),8,0),((20,(1,3076257)),9,0),((21,(1,3076257)),10,0),((22,(1,3076257)),11,0),((23,(0,3076258)),12,0),((24,(0,3076258)),13,0),((25,(0,3076258)),14,0),((26,(6,6074635)),15,2),((28,(6,6074634)),16,4),((29,(6,6074634)),17,5),((30,(6,6074634)),18,6),((31,(6,6074634)),19,7),((32,(5,6074635)),20,8),((33,(5,6074635)),21,9),((34,(5,6074635)),22,10),((35,(5,6074635)),23,11),((36,(5,6074635)),24,12),((37,(5,6074635)),25,13),((38,(5,6074635)),26,14),((39,(15,8921701)),27,15),((41,(15,8921700)),28,16),((42,(15,8921700)),29,17),((43,(15,8921700)),30,18),((44,(15,8921700)),31,19),((45,(15,8921700)),32,20),((46,(15,8921700)),33,21),((47,(14,8921701)),34,22),((48,(14,8921701)),35,23),((51,(14,8921701)),36,26),((52,(42,11283869)),37,27),((54,(42,11283869)),38,28),((55,(42,11283869)),39,29),((56,(42,11283869)),40,30),((61,(41,11283870)),41,35),((64,(41,11283869)),42,36),((65,(84,13339676)),43,37),((74,(9831770,3507989)),44,41),((77,(83,13339676)),45,42)]
private def o6q12x62 : List Note := [((0,(0,1)),1,0),((13,(1,3236551)),2,1),((14,(1,3236550)),3,0),((15,(1,3236550)),4,0),((16,(1,3236550)),5,0),((17,(1,3236550)),6,0),((18,(1,3236550)),7,0),((19,(1,3236550)),8,0),((20,(1,3236550)),9,0),((21,(1,3236550)),10,0),((22,(1,3236550)),11,0),((23,(0,3236551)),12,0),((24,(0,3236551)),13,0),((25,(0,3236551)),14,0),((26,(6,6312804)),15,2),((28,(6,6312803)),16,4),((29,(6,6312803)),17,5),((30,(6,6312803)),18,6),((31,(6,6312803)),19,7),((32,(5,6312804)),20,8),((33,(5,6312804)),21,9),((34,(5,6312804)),22,10),((35,(5,6312804)),23,11),((36,(5,6312804)),24,12),((37,(5,6312804)),25,13),((38,(5,6312804)),26,14),((39,(15,9311177)),27,15),((41,(15,9311176)),28,16),((42,(15,9311176)),29,17),((43,(15,9311176)),30,18),((44,(15,9311176)),31,19),((45,(15,9311176)),32,20),((46,(15,9311176)),33,21),((47,(14,9311177)),34,22),((48,(14,9311177)),35,23),((51,(14,9311177)),36,26),((52,(42,12158225)),37,27),((54,(42,12158224)),38,28),((55,(42,12158224)),39,29),((56,(42,12158224)),40,30),((61,(41,12158225)),41,35),((64,(41,12158225)),42,36),((65,(84,14520378)),43,37),((74,(9831770,4688692)),44,41),((77,(83,14520378)),45,42)]
private def o6q12x63 : List Note := [((0,(0,1)),1,0),((13,(1,3847311)),2,0),((14,(1,3847311)),3,0),((15,(1,3847311)),4,0),((16,(1,3847311)),5,0),((17,(1,3847311)),6,0),((18,(1,3847311)),7,0),((19,(1,3847311)),8,0),((20,(1,3847311)),9,0),((21,(1,3847311)),10,0),((22,(1,3847311)),11,0),((23,(0,3847312)),12,1),((24,(0,3847311)),13,0),((25,(0,3847311)),14,0),((26,(6,7083857)),15,5),((28,(6,7083857)),16,7),((29,(6,7083857)),17,8),((30,(6,7083857)),18,9),((31,(6,7083857)),19,10),((32,(5,7083858)),20,11),((33,(5,7083858)),21,12),((34,(5,7083858)),22,13),((35,(5,7083858)),23,14),((36,(5,7083858)),24,2),((37,(5,7083857)),25,3),((38,(5,7083857)),26,4),((39,(15,10160106)),27,17),((41,(15,10160106)),28,19),((42,(15,10160106)),29,20),((43,(15,10160106)),30,21),((44,(15,10160106)),31,22),((45,(15,10160106)),32,23),((46,(15,10160106)),33,24),((47,(14,10160107)),34,25),((48,(14,10160107)),35,26),((51,(14,10160106)),36,16),((52,(42,13158461)),37,29),((54,(42,13158461)),38,31),((55,(42,13158461)),39,32),((56,(42,13158461)),40,33),((61,(41,13158462)),41,36),((64,(41,13158461)),42,28),((65,(84,16005494)),43,39),((74,(9831770,6173808)),44,42),((77,(83,16005494)),45,38)]
private def o6q12x64 : List Note := [((0,(0,1)),1,0),((13,(1,4133948)),2,1),((14,(1,4133947)),3,0),((15,(1,4133947)),4,0),((16,(1,4133947)),5,0),((17,(1,4133947)),6,0),((18,(1,4133947)),7,0),((19,(1,4133947)),8,0),((20,(1,4133947)),9,0),((21,(1,4133947)),10,0),((22,(1,4133947)),11,0),((23,(0,4133948)),12,0),((24,(0,4133948)),13,0),((25,(0,4133948)),14,0),((26,(6,7981254)),15,2),((28,(6,7981254)),16,4),((29,(6,7981254)),17,5),((30,(6,7981254)),18,6),((31,(6,7981254)),19,7),((32,(5,7981255)),20,8),((33,(5,7981255)),21,9),((34,(5,7981255)),22,10),((35,(5,7981255)),23,11),((36,(5,7981255)),24,12),((37,(5,7981254)),25,13),((38,(5,7981254)),26,14),((39,(15,11217796)),27,15),((41,(15,11217796)),28,16),((42,(15,11217796)),29,17),((43,(15,11217796)),30,18),((44,(15,11217796)),31,19),((45,(15,11217796)),32,20),((46,(15,11217796)),33,21),((47,(14,11217797)),34,22),((48,(14,11217797)),35,23),((51,(14,11217796)),36,26),((52,(42,14294027)),37,27),((54,(42,14294027)),38,28),((55,(42,14294027)),39,29),((56,(42,14294027)),40,30),((61,(41,14294028)),41,35),((64,(41,14294027)),42,36),((65,(84,17292367)),43,37),((74,(9831770,7460681)),44,41),((77,(83,17292367)),45,42)]
private def o6q12x65 : List Note := [((0,(0,1)),1,0),((13,(1,4646899)),2,0),((14,(1,4646899)),3,0),((15,(1,4646899)),4,0),((16,(1,4646899)),5,0),((17,(1,4646899)),6,0),((18,(1,4646899)),7,0),((19,(1,4646899)),8,0),((20,(1,4646899)),9,0),((21,(1,4646899)),10,0),((22,(1,4646899)),11,0),((23,(0,4646900)),12,1),((24,(0,4646899)),13,0),((25,(0,4646899)),14,0),((26,(6,8780842)),15,5),((28,(6,8780842)),16,7),((29,(6,8780842)),17,8),((30,(6,8780842)),18,9),((31,(6,8780842)),19,10),((32,(5,8780843)),20,11),((33,(5,8780843)),21,12),((34,(5,8780843)),22,13),((35,(5,8780843)),23,14),((36,(5,8780843)),24,2),((37,(5,8780842)),25,3),((38,(5,8780842)),26,4),((39,(15,12628145)),27,17),((41,(15,12628145)),28,19),((42,(15,12628145)),29,20),((43,(15,12628145)),30,21),((44,(15,12628145)),31,22),((45,(15,12628145)),32,23),((46,(15,12628145)),33,24),((47,(14,12628145)),34,25),((48,(14,12628145)),35,26),((51,(14,12628145)),36,16),((52,(42,15864669)),37,29),((54,(42,15864669)),38,31),((55,(42,15864669)),39,32),((56,(42,15864669)),40,33),((61,(41,15864669)),41,36),((64,(41,15864669)),42,28),((65,(84,18940885)),43,39),((74,(9831770,9109198)),44,42),((77,(83,18940885)),45,38)]
private def o6q12x66 : List Note := [((0,(0,1)),1,0),((13,(1,4754962)),2,0),((14,(1,4754962)),3,0),((15,(1,4754962)),4,0),((16,(1,4754962)),5,0),((17,(1,4754962)),6,0),((18,(1,4754962)),7,0),((19,(1,4754962)),8,0),((20,(1,4754962)),9,0),((21,(1,4754962)),10,0),((22,(1,4754962)),11,1),((23,(0,4754962)),12,0),((24,(0,4754962)),13,0),((25,(0,4754962)),14,0),((26,(6,9401857)),15,6),((28,(6,9401857)),16,8),((29,(6,9401857)),17,9),((30,(6,9401857)),18,10),((31,(6,9401857)),19,11),((32,(5,9401858)),20,12),((33,(5,9401857)),21,13),((34,(5,9401857)),22,14),((35,(5,9401857)),23,2),((36,(5,9401857)),24,3),((37,(5,9401857)),25,4),((38,(5,9401857)),26,5),((39,(15,13535796)),27,18),((41,(15,13535796)),28,20),((42,(15,13535796)),29,21),((43,(15,13535796)),30,22),((44,(15,13535796)),31,23),((45,(15,13535796)),32,24),((46,(15,13535795)),33,25),((47,(14,13535796)),34,26),((48,(14,13535796)),35,15),((51,(14,13535796)),36,17),((52,(42,17383081)),37,30),((54,(42,17383081)),38,32),((55,(42,17383081)),39,33),((56,(42,17383080)),40,34),((61,(41,17383081)),41,27),((64,(41,17383081)),42,29),((65,(84,20619590)),43,40),((74,(9831770,10787903)),44,37),((77,(83,20619590)),45,39)]
private def o6q12x67 : List Note := [((0,(0,1)),1,0),((13,(1,4976731)),2,0),((14,(1,4976731)),3,0),((15,(1,4976731)),4,0),((16,(1,4976731)),5,0),((17,(1,4976731)),6,0),((18,(1,4976731)),7,0),((19,(1,4976731)),8,0),((20,(1,4976731)),9,0),((21,(1,4976731)),10,0),((22,(1,4976731)),11,1),((23,(0,4976731)),12,0),((24,(0,4976731)),13,0),((25,(0,4976731)),14,0),((26,(6,9731689)),15,6),((28,(6,9731689)),16,8),((29,(6,9731689)),17,9),((30,(6,9731689)),18,10),((31,(6,9731689)),19,11),((32,(5,9731689)),20,12),((33,(5,9731689)),21,13),((34,(5,9731689)),22,14),((35,(5,9731689)),23,2),((36,(5,9731689)),24,3),((37,(5,9731689)),25,4),((38,(5,9731689)),26,5),((39,(15,14378580)),27,18),((41,(15,14378580)),28,20),((42,(15,14378579)),29,21),((43,(15,14378579)),30,22),((44,(15,14378579)),31,23),((45,(15,14378579)),32,24),((46,(15,14378579)),33,25),((47,(14,14378580)),34,26),((48,(14,14378580)),35,15),((51,(14,14378580)),36,17),((52,(42,18512501)),37,30),((54,(42,18512501)),38,32),((55,(42,18512500)),39,33),((56,(42,18512500)),40,34),((61,(41,18512501)),41,27),((64,(41,18512501)),42,29),((65,(84,22359770)),43,40),((74,(9831770,12528084)),44,37),((77,(83,22359771)),45,39)]
private def o6q12x68 : List Note := [((0,(0,1)),1,0),((13,(1,5323818)),2,1),((14,(1,5323817)),3,0),((15,(1,5323817)),4,0),((16,(1,5323817)),5,0),((17,(1,5323817)),6,0),((18,(1,5323817)),7,0),((19,(1,5323817)),8,0),((20,(1,5323817)),9,0),((21,(1,5323817)),10,0),((22,(1,5323817)),11,0),((23,(0,5323818)),12,0),((24,(0,5323818)),13,0),((25,(0,5323818)),14,0),((26,(6,10300544)),15,2),((28,(6,10300544)),16,4),((29,(6,10300544)),17,5),((30,(6,10300544)),18,6),((31,(6,10300544)),19,7),((32,(5,10300545)),20,8),((33,(5,10300545)),21,9),((34,(5,10300545)),22,10),((35,(5,10300545)),23,11),((36,(5,10300544)),24,12),((37,(5,10300544)),25,13),((38,(5,10300544)),26,14),((39,(15,15055498)),27,15),((41,(15,15055498)),28,16),((42,(15,15055498)),29,17),((43,(15,15055498)),30,18),((44,(15,15055498)),31,19),((45,(15,15055497)),32,20),((46,(15,15055497)),33,21),((47,(14,15055498)),34,22),((48,(14,15055498)),35,23),((51,(14,15055498)),36,26),((52,(42,19702371)),37,27),((54,(42,19702371)),38,28),((55,(42,19702370)),39,29),((56,(42,19702370)),40,30),((61,(41,19702371)),41,35),((64,(41,19702371)),42,36),((65,(84,23836277)),43,37),((74,(9831770,14004590)),44,41),((77,(83,23836277)),45,42)]
private def o6q12x69 : List Note := [((0,(0,1)),1,0),((13,(1,5814463)),2,0),((14,(1,5814463)),3,0),((15,(1,5814463)),4,0),((16,(1,5814463)),5,0),((17,(1,5814463)),6,0),((18,(1,5814463)),7,0),((19,(1,5814463)),8,0),((20,(1,5814463)),9,0),((21,(1,5814463)),10,0),((22,(1,5814463)),11,1),((23,(0,5814463)),12,0),((24,(0,5814463)),13,0),((25,(0,5814463)),14,0),((26,(6,11138276)),15,6),((28,(6,11138276)),16,8),((29,(6,11138276)),17,9),((30,(6,11138276)),18,10),((31,(6,11138276)),19,11),((32,(5,11138277)),20,12),((33,(5,11138277)),21,13),((34,(5,11138277)),22,14),((35,(5,11138277)),23,2),((36,(5,11138276)),24,3),((37,(5,11138276)),25,4),((38,(5,11138276)),26,5),((39,(15,16114999)),27,18),((41,(15,16114999)),28,20),((42,(15,16114999)),29,21),((43,(15,16114999)),30,22),((44,(15,16114999)),31,23),((45,(15,16114998)),32,24),((46,(15,16114998)),33,25),((47,(14,16114999)),34,26),((48,(14,16114999)),35,15),((51,(14,16114999)),36,17),((52,(42,20869935)),37,30),((54,(42,20869934)),38,32),((55,(42,20869934)),39,33),((56,(42,20869934)),40,34),((61,(41,20869935)),41,27),((64,(41,20869935)),42,29),((65,(84,25516792)),43,40),((74,(9831770,15685106)),44,37),((77,(83,25516792)),45,39)]
private def o6q12x70 : List Note := [((0,(0,1)),1,0),((13,(1,6204127)),2,0),((14,(1,6204127)),3,0),((15,(1,6204127)),4,0),((16,(1,6204127)),5,0),((17,(1,6204127)),6,0),((18,(1,6204127)),7,0),((19,(1,6204127)),8,0),((20,(1,6204127)),9,0),((21,(1,6204127)),10,0),((22,(1,6204127)),11,0),((23,(0,6204128)),12,1),((24,(0,6204127)),13,0),((25,(0,6204127)),14,0),((26,(6,12018586)),15,5),((28,(6,12018586)),16,7),((29,(6,12018586)),17,8),((30,(6,12018586)),18,9),((31,(6,12018586)),19,10),((32,(5,12018587)),20,11),((33,(5,12018586)),21,12),((34,(5,12018586)),22,13),((35,(5,12018586)),23,14),((36,(5,12018586)),24,2),((37,(5,12018586)),25,3),((38,(5,12018586)),26,4),((39,(15,17342395)),27,17),((41,(15,17342395)),28,19),((42,(15,17342395)),29,20),((43,(15,17342395)),30,21),((44,(15,17342395)),31,22),((45,(15,17342395)),32,23),((46,(15,17342394)),33,24),((47,(14,17342395)),34,25),((48,(14,17342395)),35,26),((51,(14,17342395)),36,16),((52,(42,22319100)),37,29),((54,(42,22319100)),38,31),((55,(42,22319099)),39,32),((56,(42,22319099)),40,33),((61,(41,22319100)),41,36),((64,(41,22319100)),42,28),((65,(84,27074020)),43,39),((74,(9831770,17242334)),44,42),((77,(83,27074020)),45,38)]
private def o6q12x71 : List Note := [((0,(0,1)),1,0),((13,(1,6613056)),2,0),((14,(1,6613056)),3,0),((15,(1,6613056)),4,0),((16,(1,6613056)),5,0),((17,(1,6613056)),6,0),((18,(1,6613056)),7,0),((19,(1,6613056)),8,0),((20,(1,6613056)),9,0),((21,(1,6613056)),10,0),((22,(1,6613056)),11,1),((23,(0,6613056)),12,0),((24,(0,6613056)),13,0),((25,(0,6613056)),14,0),((26,(6,12817179)),15,6),((28,(6,12817179)),16,8),((29,(6,12817179)),17,9),((30,(6,12817179)),18,10),((31,(6,12817179)),19,11),((32,(5,12817180)),20,12),((33,(5,12817179)),21,13),((34,(5,12817179)),22,14),((35,(5,12817179)),23,2),((36,(5,12817179)),24,3),((37,(5,12817179)),25,4),((38,(5,12817179)),26,5),((39,(15,18631634)),27,18),((41,(15,18631634)),28,20),((42,(15,18631633)),29,21),((43,(15,18631633)),30,22),((44,(15,18631633)),31,23),((45,(15,18631633)),32,24),((46,(15,18631633)),33,25),((47,(14,18631634)),34,26),((48,(14,18631634)),35,15),((51,(14,18631634)),36,17),((52,(42,23955425)),37,30),((54,(42,23955425)),38,32),((55,(42,23955424)),39,33),((56,(42,23955424)),40,34),((61,(41,23955425)),41,27),((64,(41,23955425)),42,29),((65,(84,28932114)),43,40),((74,(9831770,19100428)),44,37),((77,(83,28932114)),45,39)]
private def o6q12x72 : List Note := [((0,(0,1)),1,0),((13,(1,6896686)),2,0),((14,(1,6896686)),3,0),((15,(1,6896686)),4,0),((16,(1,6896686)),5,0),((17,(1,6896686)),6,0),((18,(1,6896686)),7,0),((19,(1,6896686)),8,0),((20,(1,6896686)),9,0),((21,(1,6896686)),10,0),((22,(1,6896686)),11,0),((23,(0,6896687)),12,1),((24,(0,6896686)),13,0),((25,(0,6896686)),14,0),((26,(6,13509738)),15,5),((28,(6,13509738)),16,7),((29,(6,13509738)),17,8),((30,(6,13509738)),18,9),((31,(6,13509738)),19,10),((32,(5,13509739)),20,11),((33,(5,13509738)),21,12),((34,(5,13509738)),22,13),((35,(5,13509738)),23,14),((36,(5,13509738)),24,2),((37,(5,13509738)),25,3),((38,(5,13509738)),26,4),((39,(15,19713857)),27,17),((41,(15,19713857)),28,19),((42,(15,19713857)),29,20),((43,(15,19713856)),30,21),((44,(15,19713856)),31,22),((45,(15,19713856)),32,23),((46,(15,19713856)),33,24),((47,(14,19713857)),34,25),((48,(14,19713857)),35,26),((51,(14,19713857)),36,16),((52,(42,25528293)),37,29),((54,(42,25528293)),38,31),((55,(42,25528293)),39,32),((56,(42,25528293)),40,33),((61,(41,25528294)),41,36),((64,(41,25528294)),42,28),((65,(84,30852069)),43,39),((74,(9831770,21020383)),44,42),((77,(83,30852070)),45,38)]
private def o6q12x73 : List Note := [((0,(0,1)),1,0),((13,(1,7339117)),2,1),((14,(1,7339116)),3,0),((15,(1,7339116)),4,0),((16,(1,7339116)),5,0),((17,(1,7339116)),6,0),((18,(1,7339116)),7,0),((19,(1,7339116)),8,0),((20,(1,7339116)),9,0),((21,(1,7339116)),10,0),((22,(1,7339116)),11,0),((23,(0,7339117)),12,0),((24,(0,7339117)),13,0),((25,(0,7339117)),14,0),((26,(6,14235798)),15,2),((28,(6,14235798)),16,4),((29,(6,14235798)),17,5),((30,(6,14235798)),18,6),((31,(6,14235798)),19,7),((32,(5,14235799)),20,8),((33,(5,14235799)),21,9),((34,(5,14235799)),22,10),((35,(5,14235799)),23,11),((36,(5,14235799)),24,12),((37,(5,14235798)),25,13),((38,(5,14235798)),26,14),((39,(15,20848846)),27,15),((41,(15,20848846)),28,16),((42,(15,20848846)),29,17),((43,(15,20848846)),30,18),((44,(15,20848846)),31,19),((45,(15,20848846)),32,20),((46,(15,20848845)),33,21),((47,(14,20848846)),34,22),((48,(14,20848846)),35,23),((51,(14,20848846)),36,26),((52,(42,27052947)),37,27),((54,(42,27052947)),38,28),((55,(42,27052947)),39,29),((56,(42,27052946)),40,30),((61,(41,27052947)),41,35),((64,(41,27052947)),42,36),((65,(84,32867368)),43,37),((74,(9831770,23035682)),44,41),((77,(83,32867369)),45,42)]
private def o6q12x74 : List Note := [((0,(0,1)),1,0),((13,(1,7961729)),2,0),((14,(1,7961729)),3,0),((15,(1,7961729)),4,0),((16,(1,7961729)),5,0),((17,(1,7961729)),6,0),((18,(1,7961729)),7,0),((19,(1,7961729)),8,0),((20,(1,7961729)),9,0),((21,(1,7961729)),10,0),((22,(1,7961729)),11,0),((23,(0,7961730)),12,1),((24,(0,7961729)),13,0),((25,(0,7961729)),14,0),((26,(6,15300841)),15,5),((28,(6,15300841)),16,7),((29,(6,15300841)),17,8),((30,(6,15300841)),18,9),((31,(6,15300841)),19,10),((32,(5,15300842)),20,11),((33,(5,15300842)),21,12),((34,(5,15300842)),22,13),((35,(5,15300842)),23,14),((36,(5,15300842)),24,2),((37,(5,15300841)),25,3),((38,(5,15300841)),26,4),((39,(15,22197519)),27,17),((41,(15,22197519)),28,19),((42,(15,22197519)),29,20),((43,(15,22197519)),30,21),((44,(15,22197519)),31,22),((45,(15,22197519)),32,23),((46,(15,22197519)),33,24),((47,(14,22197519)),34,25),((48,(14,22197519)),35,26),((51,(14,22197519)),36,16),((52,(42,28810549)),37,29),((54,(42,28810549)),38,31),((55,(42,28810549)),39,32),((56,(42,28810548)),40,33),((61,(41,28810549)),41,36),((64,(41,28810549)),42,28),((65,(84,35014635)),43,39),((74,(9831770,25182948)),44,42),((77,(83,35014635)),45,38)]
private def o6q12x75 : List Note := [((0,(0,1)),1,0),((13,(1,8287487)),2,0),((14,(1,8287487)),3,0),((15,(1,8287487)),4,0),((16,(1,8287487)),5,0),((17,(1,8287487)),6,0),((18,(1,8287487)),7,0),((19,(1,8287487)),8,0),((20,(1,8287487)),9,0),((21,(1,8287487)),10,0),((22,(1,8287487)),11,1),((23,(0,8287487)),12,0),((24,(0,8287487)),13,0),((25,(0,8287487)),14,0),((26,(6,16249212)),15,6),((28,(6,16249212)),16,8),((29,(6,16249212)),17,9),((30,(6,16249212)),18,10),((31,(6,16249212)),19,11),((32,(5,16249213)),20,12),((33,(5,16249212)),21,13),((34,(5,16249212)),22,14),((35,(5,16249212)),23,2),((36,(5,16249212)),24,3),((37,(5,16249212)),25,4),((38,(5,16249212)),26,5),((39,(15,23588320)),27,18),((41,(15,23588320)),28,20),((42,(15,23588320)),29,21),((43,(15,23588320)),30,22),((44,(15,23588320)),31,23),((45,(15,23588320)),32,24),((46,(15,23588319)),33,25),((47,(14,23588320)),34,26),((48,(14,23588320)),35,15),((51,(14,23588320)),36,17),((52,(42,30484980)),37,30),((54,(42,30484980)),38,32),((55,(42,30484980)),39,33),((56,(42,30484979)),40,34),((61,(41,30484980)),41,27),((64,(41,30484980)),42,29),((65,(84,37097994)),43,40),((74,(9831770,27266308)),44,37),((77,(83,37097995)),45,39)]
private def o6q12x76 : List Note := [((0,(0,1)),1,0),((13,(1,8968888)),2,0),((14,(1,8968888)),3,0),((15,(1,8968888)),4,0),((16,(1,8968888)),5,0),((17,(1,8968888)),6,0),((18,(1,8968888)),7,0),((19,(1,8968888)),8,0),((20,(1,8968888)),9,0),((21,(1,8968888)),10,0),((22,(1,8968888)),11,0),((23,(0,8968889)),12,1),((24,(0,8968888)),13,0),((25,(0,8968888)),14,0),((26,(6,17256371)),15,5),((28,(6,17256371)),16,7),((29,(6,17256371)),17,8),((30,(6,17256371)),18,9),((31,(6,17256371)),19,10),((32,(5,17256372)),20,11),((33,(5,17256371)),21,12),((34,(5,17256371)),22,13),((35,(5,17256371)),23,14),((36,(5,17256371)),24,2),((37,(5,17256371)),25,3),((38,(5,17256371)),26,4),((39,(15,25218092)),27,17),((41,(15,25218092)),28,19),((42,(15,25218092)),29,20),((43,(15,25218091)),30,21),((44,(15,25218091)),31,22),((45,(15,25218091)),32,23),((46,(15,25218091)),33,24),((47,(14,25218092)),34,25),((48,(14,25218092)),35,26),((51,(14,25218092)),36,16),((52,(42,32557182)),37,29),((54,(42,32557182)),38,31),((55,(42,32557182)),39,32),((56,(42,32557181)),40,33),((61,(41,32557182)),41,36),((64,(41,32557182)),42,28),((65,(84,39453827)),43,39),((74,(9831770,29622140)),44,42),((77,(83,39453827)),45,38)]
private def o6q12x77 : List Note := [((0,(0,1)),1,0),((13,(1,9878738)),2,0),((14,(1,9878738)),3,0),((15,(1,9878738)),4,0),((16,(1,9878738)),5,0),((17,(1,9878738)),6,0),((18,(1,9878738)),7,0),((19,(1,9878738)),8,0),((20,(1,9878738)),9,0),((21,(1,9878738)),10,0),((22,(1,9878738)),11,1),((23,(0,9878738)),12,0),((24,(0,9878738)),13,0),((25,(0,9878738)),14,0),((26,(6,18847622)),15,6),((28,(6,18847622)),16,8),((29,(6,18847622)),17,9),((30,(6,18847622)),18,10),((31,(6,18847622)),19,11),((32,(5,18847623)),20,12),((33,(5,18847622)),21,13),((34,(5,18847622)),22,14),((35,(5,18847622)),23,2),((36,(5,18847622)),24,3),((37,(5,18847622)),25,4),((38,(5,18847622)),26,5),((39,(15,27135101)),27,18),((41,(15,27135101)),28,20),((42,(15,27135100)),29,21),((43,(15,27135100)),30,22),((44,(15,27135100)),31,23),((45,(15,27135100)),32,24),((46,(15,27135100)),33,25),((47,(14,27135101)),34,26),((48,(14,27135101)),35,15),((51,(14,27135101)),36,17),((52,(42,35096803)),37,30),((54,(42,35096803)),38,32),((55,(42,35096803)),39,33),((56,(42,35096803)),40,34),((61,(41,35096804)),41,27),((64,(41,35096804)),42,29),((65,(84,42435878)),43,40),((74,(9831770,32604192)),44,37),((77,(83,42435879)),45,39)]
private def o6q12x78 : List Note := [((0,(0,1)),1,0),((13,(1,10068709)),2,1),((14,(1,10068708)),3,0),((15,(1,10068708)),4,0),((16,(1,10068708)),5,0),((17,(1,10068708)),6,0),((18,(1,10068708)),7,0),((19,(1,10068708)),8,0),((20,(1,10068708)),9,0),((21,(1,10068708)),10,0),((22,(1,10068708)),11,0),((23,(0,10068709)),12,0),((24,(0,10068709)),13,0),((25,(0,10068709)),14,0),((26,(6,19947442)),15,2),((28,(6,19947442)),16,4),((29,(6,19947442)),17,5),((30,(6,19947442)),18,6),((31,(6,19947442)),19,7),((32,(5,19947443)),20,8),((33,(5,19947443)),21,9),((34,(5,19947443)),22,10),((35,(5,19947443)),23,11),((36,(5,19947442)),24,12),((37,(5,19947442)),25,13),((38,(5,19947442)),26,14),((39,(15,28916322)),27,15),((41,(15,28916322)),28,16),((42,(15,28916322)),29,17),((43,(15,28916322)),30,18),((44,(15,28916322)),31,19),((45,(15,28916322)),32,20),((46,(15,28916321)),33,21),((47,(14,28916322)),34,22),((48,(14,28916322)),35,23),((51,(14,28916322)),36,26),((52,(42,37203783)),37,27),((54,(42,37203783)),38,28),((55,(42,37203782)),39,29),((56,(42,37203782)),40,30),((61,(41,37203783)),41,35),((64,(41,37203783)),42,36),((65,(84,45165470)),43,37),((74,(9831770,35333784)),44,41),((77,(83,45165471)),45,42)]
private def o6q12x79 : List Note := [((0,(0,1)),1,0),((13,(1,11059983)),2,0),((14,(1,11059983)),3,0),((15,(1,11059983)),4,0),((16,(1,11059983)),5,0),((17,(1,11059983)),6,0),((18,(1,11059983)),7,0),((19,(1,11059983)),8,0),((20,(1,11059983)),9,0),((21,(1,11059983)),10,0),((22,(1,11059983)),11,1),((23,(0,11059983)),12,0),((24,(0,11059983)),13,0),((25,(0,11059983)),14,0),((26,(6,21128687)),15,6),((28,(6,21128687)),16,8),((29,(6,21128687)),17,9),((30,(6,21128687)),18,10),((31,(6,21128687)),19,11),((32,(5,21128688)),20,12),((33,(5,21128688)),21,13),((34,(5,21128688)),22,14),((35,(5,21128688)),23,2),((36,(5,21128687)),24,3),((37,(5,21128687)),25,4),((38,(5,21128687)),26,5),((39,(15,31007417)),27,18),((41,(15,31007417)),28,20),((42,(15,31007417)),29,21),((43,(15,31007417)),30,22),((44,(15,31007417)),31,23),((45,(15,31007416)),32,24),((46,(15,31007416)),33,25),((47,(14,31007417)),34,26),((48,(14,31007417)),35,15),((51,(14,31007417)),36,17),((52,(42,39976279)),37,30),((54,(42,39976279)),38,32),((55,(42,39976278)),39,33),((56,(42,39976278)),40,34),((61,(41,39976279)),41,27),((64,(41,39976279)),42,29),((65,(84,48263724)),43,40),((74,(9831770,38432038)),44,37),((77,(83,48263724)),45,39)]
private def o6q12x80 : List Note := [((0,(0,1)),1,0),((13,(1,11266706)),2,0),((14,(1,11266706)),3,0),((15,(1,11266706)),4,0),((16,(1,11266706)),5,0),((17,(1,11266706)),6,0),((18,(1,11266706)),7,0),((19,(1,11266706)),8,0),((20,(1,11266706)),9,0),((21,(1,11266706)),10,0),((22,(1,11266706)),11,0),((23,(0,11266707)),12,1),((24,(0,11266706)),13,0),((25,(0,11266706)),14,0),((26,(6,22326685)),15,5),((28,(6,22326685)),16,7),((29,(6,22326685)),17,8),((30,(6,22326685)),18,9),((31,(6,22326685)),19,10),((32,(5,22326686)),20,11),((33,(5,22326685)),21,12),((34,(5,22326685)),22,13),((35,(5,22326685)),23,14),((36,(5,22326685)),24,2),((37,(5,22326685)),25,3),((38,(5,22326685)),26,4),((39,(15,32395385)),27,17),((41,(15,32395385)),28,19),((42,(15,32395385)),29,20),((43,(15,32395385)),30,21),((44,(15,32395385)),31,22),((45,(15,32395385)),32,23),((46,(15,32395384)),33,24),((47,(14,32395385)),34,25),((48,(14,32395385)),35,26),((51,(14,32395385)),36,16),((52,(42,42274097)),37,29),((54,(42,42274097)),38,31),((55,(42,42274096)),39,32),((56,(42,42274096)),40,33),((61,(41,42274097)),41,36),((64,(41,42274097)),42,28),((65,(84,51242943)),43,39),((74,(9831770,41411257)),44,42),((77,(83,51242944)),45,38)]
private def o6q12x81 : List Note := [((0,(0,1)),1,0),((13,(1,11904289)),2,0),((14,(1,11904289)),3,0),((15,(1,11904289)),4,0),((16,(1,11904289)),5,0),((17,(1,11904289)),6,0),((18,(1,11904289)),7,0),((19,(1,11904289)),8,0),((20,(1,11904289)),9,0),((21,(1,11904289)),10,0),((22,(1,11904289)),11,1),((23,(0,11904289)),12,0),((24,(0,11904289)),13,0),((25,(0,11904289)),14,0),((26,(6,23170991)),15,6),((28,(6,23170991)),16,8),((29,(6,23170991)),17,9),((30,(6,23170991)),18,10),((31,(6,23170991)),19,11),((32,(5,23170992)),20,12),((33,(5,23170991)),21,13),((34,(5,23170991)),22,14),((35,(5,23170991)),23,2),((36,(5,23170991)),24,3),((37,(5,23170991)),25,4),((38,(5,23170991)),26,5),((39,(15,34230966)),27,18),((41,(15,34230966)),28,20),((42,(15,34230965)),29,21),((43,(15,34230965)),30,22),((44,(15,34230965)),31,23),((45,(15,34230965)),32,24),((46,(15,34230965)),33,25),((47,(14,34230966)),34,26),((48,(14,34230966)),35,15),((51,(14,34230966)),36,17),((52,(42,44299648)),37,30),((54,(42,44299648)),38,32),((55,(42,44299647)),39,33),((56,(42,44299647)),40,34),((61,(41,44299648)),41,27),((64,(41,44299648)),42,29),((65,(84,54178344)),43,40),((74,(9831770,44346658)),44,37),((77,(83,54178344)),45,39)]
private def o6q12x82 : List Note := [((0,(0,1)),1,0),((13,(1,12344125)),2,1),((14,(1,12344124)),3,0),((15,(1,12344124)),4,0),((16,(1,12344124)),5,0),((17,(1,12344124)),6,0),((18,(1,12344124)),7,0),((19,(1,12344124)),8,0),((20,(1,12344124)),9,0),((21,(1,12344124)),10,0),((22,(1,12344124)),11,0),((23,(0,12344125)),12,0),((24,(0,12344125)),13,0),((25,(0,12344125)),14,0),((26,(6,24248409)),15,2),((28,(6,24248409)),16,4),((29,(6,24248409)),17,5),((30,(6,24248409)),18,6),((31,(6,24248409)),19,7),((32,(5,24248410)),20,8),((33,(5,24248410)),21,9),((34,(5,24248410)),22,10),((35,(5,24248410)),23,11),((36,(5,24248409)),24,12),((37,(5,24248409)),25,13),((38,(5,24248409)),26,14),((39,(15,35515107)),27,15),((41,(15,35515107)),28,16),((42,(15,35515107)),29,17),((43,(15,35515107)),30,18),((44,(15,35515107)),31,19),((45,(15,35515107)),32,20),((46,(15,35515106)),33,21),((47,(14,35515107)),34,22),((48,(14,35515107)),35,23),((51,(14,35515107)),36,26),((52,(42,46575064)),37,27),((54,(42,46575064)),38,28),((55,(42,46575063)),39,29),((56,(42,46575063)),40,30),((61,(41,46575064)),41,35),((64,(41,46575064)),42,36),((65,(84,56643731)),43,37),((74,(9831770,46812044)),44,41),((77,(83,56643731)),45,42)]
private def o6q12x83 : List Note := [((0,(0,1)),1,0),((13,(1,13026590)),2,0),((14,(1,13026590)),3,0),((15,(1,13026590)),4,0),((16,(1,13026590)),5,0),((17,(1,13026590)),6,0),((18,(1,13026590)),7,0),((19,(1,13026590)),8,0),((20,(1,13026590)),9,0),((21,(1,13026590)),10,0),((22,(1,13026590)),11,0),((23,(0,13026591)),12,1),((24,(0,13026590)),13,0),((25,(0,13026590)),14,0),((26,(6,25370710)),15,5),((28,(6,25370710)),16,7),((29,(6,25370710)),17,8),((30,(6,25370710)),18,9),((31,(6,25370710)),19,10),((32,(5,25370711)),20,11),((33,(5,25370711)),21,12),((34,(5,25370711)),22,13),((35,(5,25370711)),23,14),((36,(5,25370711)),24,2),((37,(5,25370710)),25,3),((38,(5,25370710)),26,4),((39,(15,37274991)),27,17),((41,(15,37274991)),28,19),((42,(15,37274991)),29,20),((43,(15,37274991)),30,21),((44,(15,37274991)),31,22),((45,(15,37274991)),32,23),((46,(15,37274990)),33,24),((47,(14,37274991)),34,25),((48,(14,37274991)),35,26),((51,(14,37274991)),36,16),((52,(42,48541671)),37,29),((54,(42,48541671)),38,31),((55,(42,48541671)),39,32),((56,(42,48541670)),40,33),((61,(41,48541671)),41,36),((64,(41,48541671)),42,28),((65,(84,59601612)),43,39),((74,(9831770,49769926)),44,42),((77,(83,59601613)),45,38)]
private def o6q12x84 : List Note := [((0,(0,1)),1,0),((13,(1,13980097)),2,0),((14,(1,13980097)),3,0),((15,(1,13980097)),4,0),((16,(1,13980097)),5,0),((17,(1,13980097)),6,0),((18,(1,13980097)),7,0),((19,(1,13980097)),8,0),((20,(1,13980097)),9,0),((21,(1,13980097)),10,0),((22,(1,13980097)),11,1),((23,(0,13980097)),12,0),((24,(0,13980097)),13,0),((25,(0,13980097)),14,0),((26,(6,27006683)),15,6),((28,(6,27006683)),16,8),((29,(6,27006683)),17,9),((30,(6,27006683)),18,10),((31,(6,27006683)),19,11),((32,(5,27006684)),20,12),((33,(5,27006683)),21,13),((34,(5,27006683)),22,14),((35,(5,27006683)),23,2),((36,(5,27006683)),24,3),((37,(5,27006683)),25,4),((38,(5,27006683)),26,5),((39,(15,39350799)),27,18),((41,(15,39350799)),28,20),((42,(15,39350799)),29,21),((43,(15,39350799)),30,22),((44,(15,39350799)),31,23),((45,(15,39350799)),32,24),((46,(15,39350798)),33,25),((47,(14,39350799)),34,26),((48,(14,39350799)),35,15),((51,(14,39350799)),36,17),((52,(42,51255062)),37,30),((54,(42,51255062)),38,32),((55,(42,51255061)),39,33),((56,(42,51255061)),40,34),((61,(41,51255062)),41,27),((64,(41,51255062)),42,29),((65,(84,62521726)),43,40),((74,(9831770,52690040)),44,37),((77,(83,62521727)),45,39)]
private def o6q12x85 : List Note := [((13,(1,14476017)),2,0),((14,(1,13494118)),3,0),((15,(1,14476017)),4,0),((16,(1,14476017)),5,0),((17,(1,14476017)),6,0),((18,(1,8333848)),7,0),((19,(1,14476017)),8,0),((20,(1,14476017)),9,0),((21,(1,14476017)),10,0),((22,(1,8137743)),11,0),((23,(0,14476018)),12,1),((24,(0,14476017)),13,0),((25,(0,14476017)),14,0),((26,(6,28456110)),15,5),((28,(6,28456110)),16,7),((29,(6,28456110)),17,8),((30,(6,28456110)),18,9),((31,(6,23578334)),19,10),((32,(5,28456111)),20,11),((33,(5,28456110)),21,12),((34,(5,28456110)),22,13),((35,(5,28456110)),23,14),((36,(5,28456110)),24,2),((37,(5,28456110)),25,3),((38,(5,28456110)),26,4),((39,(15,41482692)),27,17),((41,(15,41482692)),28,19),((42,(15,41482692)),29,20),((43,(15,41482691)),30,21),((44,(15,38307193)),31,22),((45,(15,41482691)),32,23),((46,(15,41482691)),33,24),((47,(14,41482692)),34,25),((48,(14,41482692)),35,26),((51,(14,41482692)),36,16),((52,(42,53826790)),37,29),((54,(42,53826790)),38,31),((55,(42,53826790)),39,32),((56,(42,53826789)),40,33),((61,(41,53826790)),41,36),((64,(41,53826790)),42,28),((65,(84,65731037)),43,39),((74,(9831770,55899351)),44,42),((77,(83,65731038)),45,38)]
private def o6q12x86 : List Note := [((13,(1,5993800)),1,0),((14,(1,13494118)),2,0),((15,(1,11776701)),3,0),((16,(1,14728867)),4,0),((17,(1,14728867)),5,0),((18,(1,3190441)),6,0),((19,(1,14728867)),7,0),((20,(1,14728867)),8,0),((21,(1,14728867)),9,0),((22,(1,6189904)),10,0),((23,(0,14728868)),11,0),((24,(0,14728868)),12,0),((25,(0,12815196)),13,0),((26,(6,29204880)),14,1),((28,(6,29204880)),15,3),((29,(6,29204880)),16,4),((30,(6,29204880)),17,5),((31,(6,23062711)),18,6),((32,(5,29204881)),19,7),((33,(5,29204881)),20,8),((34,(5,29204881)),21,9),((35,(5,22866607)),22,10),((36,(5,29204881)),23,11),((37,(5,29204880)),24,12),((38,(5,29204880)),25,13),((39,(15,43184969)),26,14),((41,(15,43184969)),27,15),((42,(15,43184969)),28,16),((43,(15,43184969)),29,17),((44,(15,38307193)),30,18),((45,(15,43184969)),31,19),((46,(15,43184968)),32,20),((47,(14,43184969)),33,21),((48,(14,43184969)),34,22),((51,(14,43184969)),35,25),((52,(42,56211533)),36,26),((54,(42,56211533)),37,27),((55,(42,56211533)),38,28),((56,(42,56211532)),39,29),((61,(41,56211533)),40,34),((64,(41,56211533)),41,35),((65,(84,68555616)),42,36),((74,(9831770,58723929)),43,40),((77,(83,68555616)),44,41)]
private def o6q12x87 : List Note := [((13,(1,2806175)),1,0),((14,(1,13494118)),2,0),((15,(1,10031118)),3,0),((16,(1,3209722)),4,0),((17,(1,2610070)),5,0),((19,(1,10148380)),7,0),((20,(1,12037324)),8,0),((21,(1,8552122)),9,0),((22,(1,1562120)),10,0),((23,(0,15135614)),11,0),((24,(0,14139008)),12,0),((25,(0,8187412)),13,0),((26,(6,21238286)),14,1),((28,(6,27021187)),15,3),((29,(6,29973353)),16,4),((30,(6,29973353)),17,5),((31,(6,18434927)),18,6),((32,(5,29973354)),19,7),((33,(5,29973354)),20,8),((34,(5,29973354)),21,9),((35,(5,21434391)),22,10),((36,(5,29973354)),23,11),((37,(5,29973354)),24,12),((38,(5,28059682)),25,13),((39,(15,44449362)),26,14),((41,(15,44449362)),27,15),((42,(15,44449362)),28,16),((43,(15,44449362)),29,17),((44,(15,38307193)),30,18),((45,(15,44449362)),31,19),((46,(15,44449362)),32,20),((47,(14,44449363)),33,21),((48,(14,38111089)),34,22),((51,(14,44449362)),35,25),((52,(42,58429433)),36,26),((54,(42,58429433)),37,27),((55,(42,58429433)),38,28),((56,(42,58429433)),39,29),((61,(41,58429433)),40,34),((64,(41,58429433)),41,35),((65,(84,71455982)),42,36),((74,(9831770,61624295)),43,40),((77,(83,71455982)),44,41)]
private def o6q12x88 : List Note := [((14,(1,6386765)),2,0),((16,(1,1454313)),4,0),((19,(1,8392971)),6,0),((20,(1,7396365)),7,0),((21,(1,1444769)),8,0),((23,(0,10494655)),10,0),((24,(0,7031655)),11,0),((26,(6,19482877)),13,5),((28,(6,27021187)),14,6),((29,(6,28910131)),15,7),((30,(6,25424929)),16,8),((31,(6,18434927)),17,9),((32,(5,32008421)),18,10),((33,(5,31011815)),19,11),((34,(5,25060219)),20,12),((35,(5,19678982)),21,1),((36,(5,30366925)),22,2),((37,(5,26903925)),23,3),((38,(5,20082529)),24,4),((39,(15,46846156)),25,16),((41,(15,46846156)),26,18),((42,(15,46846156)),27,19),((43,(15,46846156)),28,20),((44,(15,38307193)),29,21),((45,(15,46846156)),30,22),((46,(15,46846156)),31,23),((47,(14,44932485)),32,24),((48,(14,38111089)),33,13),((51,(14,46846156)),34,15),((52,(42,61322147)),35,28),((54,(42,61322147)),36,30),((55,(42,61322147)),37,31),((56,(42,61322147)),38,32),((61,(41,61322147)),39,25),((64,(41,61322147)),40,27),((65,(84,75302203)),41,38),((74,(9831770,65470516)),42,35),((77,(83,75302203)),43,37)]
private def o6q12x89 : List Note := [((20,(1,4907769)),4,0),((21,(1,1444769)),5,0),((24,(0,4543059)),7,0),((26,(6,19482877)),8,2),((28,(6,12848042)),9,0),((29,(6,26421535)),10,3),((30,(6,25424929)),11,4),((32,(5,17835276)),13,0),((33,(5,28523219)),14,6),((34,(5,25060219)),15,7),((35,(5,9416859)),16,0),((36,(5,16193780)),17,0),((37,(5,24415329)),18,1),((38,(5,17593933)),19,0),((39,(15,46938691)),20,10),((41,(15,36463487)),21,12),((42,(15,50036980)),22,13),((43,(15,49040374)),23,14),((44,(15,12824651)),24,15),((45,(15,37707541)),25,16),((46,(15,48395484)),26,17),((47,(14,44932485)),27,18),((48,(14,38111089)),28,19),((51,(14,45049747)),29,9),((52,(42,64874698)),30,22),((54,(42,56335735)),31,24),((55,(42,64874698)),32,25),((56,(42,64874698)),33,26),((61,(41,64874698)),34,29),((64,(41,64874698)),35,21),((65,(84,79350674)),36,32),((74,(9831770,69518987)),37,35),((77,(83,79350674)),38,31)]
private def o6q12x90 : List Note := [((26,(6,16597327)),4,0),((28,(6,12848042)),5,0),((29,(6,23535985)),6,1),((30,(6,20072985)),7,2),((32,(5,14949726)),8,0),((33,(5,23171275)),9,3),((34,(5,12837657)),10,0),((35,(5,9416859)),11,0),((36,(5,10841836)),12,0),((37,(5,12192767)),13,0),((38,(5,17593933)),14,0),((39,(15,44053141)),15,7),((41,(15,36463487)),16,8),((42,(15,47151430)),17,9),((43,(15,43688430)),18,10),((44,(15,12824651)),19,11),((45,(15,34821991)),20,12),((46,(15,43043540)),21,13),((47,(14,32709923)),22,14),((48,(14,38111089)),23,4),((51,(14,45049747)),24,6),((52,(42,67668568)),25,18),((54,(42,56335735)),26,20),((55,(42,67023678)),27,21),((56,(42,63560678)),28,22),((61,(41,65566885)),29,15),((64,(41,68665174)),30,17),((65,(84,83502877)),31,28),((74,(9831770,73671190)),32,25),((77,(83,83502877)),33,27)]
private def o6q12x91 : List Note := [((26,(6,7775363)),1,0),((28,(6,5264494)),2,0),((29,(6,15952437)),3,0),((30,(6,12489437)),4,0),((32,(5,11206547)),5,0),((33,(5,19428096)),6,0),((34,(5,9094478)),7,0),((36,(5,10841836)),9,0),((37,(5,12192767)),10,0),((38,(5,8771969)),11,0),((39,(15,36469593)),12,1),((41,(15,32720308)),13,2),((42,(15,43408251)),14,3),((43,(15,39945251)),15,4),((44,(15,12824651)),16,0),((45,(15,34821991)),17,5),((46,(15,43043540)),18,6),((47,(14,32709923)),19,7),((48,(14,29289125)),20,8),((51,(14,37466199)),21,11),((52,(42,63925389)),22,12),((54,(42,56335735)),23,13),((55,(42,67023678)),24,14),((56,(42,63560678)),25,15),((61,(41,57983337)),26,20),((64,(41,64921995)),27,21),((65,(84,87540801)),28,22),((74,(9831770,75607431)),29,26),((77,(83,88537407)),30,27),((87,(102357241,1017994)),0,29)]
private def o6q12x92 : List Note := [((26,(6,7775363)),1,0),((29,(6,4267888)),3,0),((30,(6,12489437)),4,0),((33,(5,7743547)),6,0),((34,(5,9094478)),7,0),((37,(5,508218)),9,0),((39,(15,36469593)),11,3),((41,(15,9726362)),12,0),((42,(15,31723702)),13,5),((43,(15,39945251)),14,6),((45,(15,11828045)),16,0),((46,(15,31358991)),17,8),((47,(14,32709923)),18,9),((48,(14,29289125)),19,10),((51,(14,25781650)),20,2),((52,(42,63925389)),21,13),((54,(42,33341789)),22,15),((55,(42,55339129)),23,16),((56,(42,63560678)),24,17),((61,(41,57983337)),25,20),((64,(41,53237446)),26,12),((65,(84,87540801)),27,23),((74,(9831770,75607431)),28,26),((77,(83,76852858)),29,22),((87,(102357241,6697414)),30,29)]
private def o6q12x93 : List Note := [((26,(6,5308969)),1,0),((29,(6,1801494)),2,0),((30,(6,3152425)),3,0),((39,(15,34003199)),7,3),((41,(15,9726362)),8,0),((42,(15,29257308)),9,4),((43,(15,30608239)),10,5),((45,(15,9361651)),11,0),((46,(15,22021979)),12,6),((47,(14,20627160)),13,0),((48,(14,29289125)),14,1),((51,(14,25781650)),15,2),((52,(42,61458995)),16,10),((54,(42,33341789)),17,11),((55,(42,52872735)),18,12),((56,(42,54223666)),19,13),((61,(41,57983337)),20,7),((64,(41,53237446)),21,9),((65,(84,85074407)),22,19),((74,(9831770,75607431)),23,16),((77,(83,76852858)),24,18),((87,(102357241,6697414)),25,22)]
private def o6q12x94 : List Note := [((39,(15,28924414)),4,1),((41,(15,5885993)),5,0),((42,(15,25416939)),6,2),((43,(15,26767870)),7,3),((45,(15,9361651)),8,0),((46,(15,22021979)),9,0),((47,(14,20627160)),10,0),((48,(14,18833190)),11,0),((51,(14,20702865)),12,0),((52,(42,57618626)),13,4),((54,(42,33341789)),14,5),((55,(42,52872735)),15,6),((56,(42,54223666)),16,7),((61,(41,52904552)),17,11),((64,(41,49397077)),18,12),((65,(84,85074407)),19,13),((74,(9831770,71767062)),20,17),((77,(83,76852858)),21,18),((87,(102357241,6697414)),22,20)]
private def o6q12x95 : List Note := [((39,(15,22053796)),1,0),((41,(15,5885993)),2,0),((42,(15,18546321)),3,0),((43,(15,17151501)),4,0),((45,(15,2491033)),5,0),((46,(15,12405610)),6,0),((47,(14,6553544)),7,0),((48,(14,18833190)),8,0),((51,(14,20702865)),9,0),((52,(42,50748008)),10,4),((54,(42,33341789)),11,5),((55,(42,46002117)),12,6),((56,(42,44607297)),13,7),((61,(41,52904552)),14,1),((64,(41,49397077)),15,3),((65,(84,78203789)),16,13),((74,(9831770,71767062)),17,10),((77,(83,76852858)),18,12),((87,(102357241,6697414)),19,16)]
private def o6q12x96 : List Note := [((39,(15,15438230)),1,0),((41,(15,4647577)),2,0),((42,(15,17307905)),3,0),((43,(15,15913085)),4,0),((45,(15,2491033)),5,0),((46,(15,12405610)),6,0),((47,(14,6553544)),7,0),((48,(14,10762821)),8,0),((51,(14,14087299)),9,0),((52,(42,49509592)),10,1),((54,(42,33341789)),11,2),((55,(42,46002117)),12,3),((56,(42,44607297)),13,4),((61,(41,46288986)),14,8),((64,(41,48158661)),15,9),((65,(84,78203789)),16,10),((74,(9831770,70528646)),17,14),((77,(83,76852858)),18,15),((87,(102357241,6697414)),19,17)]
private def o6q12x97 : List Note := [((39,(15,8606277)),1,0),((42,(15,11930755)),3,0),((43,(15,10535935)),4,0),((45,(15,2491033)),5,0),((46,(15,12405610)),6,0),((47,(14,6553544)),7,0),((51,(14,7255346)),9,0),((52,(42,44132442)),10,1),((54,(42,33341789)),11,2),((55,(42,46002117)),12,3),((56,(42,44607297)),13,4),((61,(41,39457033)),14,8),((64,(41,42781511)),15,9),((65,(84,78203789)),16,10),((74,(9831770,65151496)),17,14),((77,(83,76852858)),18,15),((87,(102357241,6697414)),19,17)]
private def o6q12x98 : List Note := [((39,(15,5860526)),1,0),((42,(15,9185004)),2,0),((43,(15,3332937)),3,0),((46,(15,5202612)),5,0),((51,(14,7255346)),7,0),((52,(42,41386691)),8,3),((54,(42,33341789)),9,4),((55,(42,43256366)),10,5),((56,(42,37404299)),11,6),((61,(41,39457033)),12,1),((64,(41,42781511)),13,2),((65,(84,75458038)),14,11),((74,(9831770,65151496)),15,8),((77,(83,76852858)),16,10),((87,(102357241,6697414)),17,14)]
private def o6q12x99 : List Note := [((39,(15,5860526)),1,0),((43,(15,3332937)),3,0),((52,(42,41386691)),6,2),((54,(42,19093466)),7,0),((55,(42,31946969)),8,0),((56,(42,37404299)),9,4),((61,(41,39457033)),10,5),((64,(41,31472114)),11,0),((65,(84,75458038)),12,8),((74,(9831770,65151496)),13,11),((77,(83,65543461)),14,7),((87,(102357241,6697414)),15,14)]
private def o6q12x100 : List Note := [((39,(15,1403279)),1,0),((52,(42,36929444)),3,2),((54,(42,19093466)),4,0),((55,(42,27489722)),5,0),((56,(42,29184755)),6,0),((61,(41,39457033)),7,1),((64,(41,31472114)),8,0),((65,(84,71000791)),9,6),((74,(9831770,65151496)),10,3),((77,(83,65543461)),11,5),((87,(102357241,6697414)),12,9)]
private def o6q12x101 : List Note := [((52,(42,35474641)),2,1),((54,(42,19093466)),3,0),((55,(42,27489722)),4,0),((56,(42,29184755)),5,0),((61,(41,33894762)),6,0),((64,(41,30017311)),7,0),((65,(84,71000791)),8,2),((74,(9831770,63696693)),9,6),((77,(83,65543461)),10,7),((87,(102357241,6697414)),11,9)]
private def o6q12x102 : List Note := [((52,(42,31367173)),1,0),((54,(42,19093466)),2,0),((55,(42,27489722)),3,0),((56,(42,29184755)),4,0),((61,(41,28158724)),5,0),((64,(41,25909843)),6,0),((65,(84,71000791)),7,1),((74,(9831770,59589225)),8,5),((77,(83,65543461)),9,6),((87,(102357241,6697414)),10,8)]
private def o6q12x103 : List Note := [((52,(42,27604876)),1,0),((54,(42,19093466)),2,0),((55,(42,23727425)),3,0),((56,(42,21981375)),4,0),((61,(41,28158724)),5,0),((64,(41,25909843)),6,0),((65,(84,67238494)),7,4),((74,(9831770,59589225)),8,1),((77,(83,65543461)),9,3),((87,(102357241,6697414)),10,7)]
private def o6q12x104 : List Note := [((52,(42,25976306)),1,0),((54,(42,19093466)),2,0),((55,(42,23727425)),3,0),((56,(42,21981375)),4,0),((61,(41,20737143)),5,0),((64,(41,24281273)),6,0),((65,(84,67238494)),7,1),((74,(9831770,57960655)),8,5),((77,(83,65543461)),9,6),((87,(102357241,6697414)),10,8)]
private def o6q12x105 : List Note := [((52,(42,20183295)),1,0),((54,(42,19093466)),2,0),((55,(42,23727425)),3,0),((56,(42,21981375)),4,0),((64,(41,18488262)),6,0),((65,(84,67238494)),7,1),((74,(9831770,52167644)),8,5),((77,(83,65543461)),9,6),((87,(102357241,6697414)),10,8)]
private def o6q12x106 : List Note := [((52,(42,16742212)),1,0),((54,(42,19093466)),2,0),((55,(42,20286342)),3,0),((56,(42,7632871)),4,0),((64,(41,18488262)),5,0),((65,(84,63797411)),6,4),((74,(9831770,52167644)),7,1),((77,(83,65543461)),8,3),((87,(102357241,6697414)),9,6)]
private def o6q12x107 : List Note := [((52,(42,16742212)),1,0),((54,(42,11792980)),2,0),((55,(42,17347416)),3,0),((56,(42,7632871)),4,0),((64,(41,15549336)),5,0),((65,(84,63797411)),6,3),((74,(9831770,52167644)),7,5),((77,(83,62604535)),8,2),((87,(102357241,6697414)),9,8)]
private def o6q12x108 : List Note := [((52,(42,5834791)),1,0),((54,(42,11792980)),2,0),((55,(42,6439995)),3,0),((64,(41,15549336)),5,0),((65,(84,52889990)),6,4),((74,(9831770,52167644)),7,1),((77,(83,62604535)),8,3),((87,(102357241,6697414)),9,6)]
private def o6q12x109 : List Note := [((52,(42,5834791)),1,0),((54,(42,4133018)),2,0),((55,(42,2078435)),3,0),((64,(41,11187776)),4,0),((65,(84,52889990)),5,3),((74,(9831770,52167644)),6,4),((77,(83,58242975)),7,2),((87,(102357241,6697414)),8,7)]
private def o6q12x110 : List Note := [((54,(42,4133018)),2,0),((55,(42,2078435)),3,0),((65,(84,52889990)),5,1),((74,(9831770,31894208)),6,0),((77,(83,58242975)),7,4),((87,(102357241,6697414)),8,6)]
private def o6q12x111 : List Note := [((54,(42,156129)),1,0),((65,(84,52889990)),3,2),((74,(9831770,31894208)),4,0),((77,(83,54944573)),5,1),((87,(102357241,6697414)),6,5)]
private def o6q12x112 : List Note := [((65,(84,52889990)),2,0),((74,(9831770,31894208)),3,0),((77,(83,54266086)),4,1),((87,(102357241,6697414)),5,4)]
private def o6q12x113 : List Note := [((65,(84,52889990)),1,0),((74,(9831770,31894208)),2,0),((77,(83,48605858)),3,0),((87,(102357241,6697414)),4,3)]
private def o6q12x114 : List Note := [((65,(84,50777445)),1,0),((74,(9831770,31894208)),2,0),((77,(83,48605858)),3,0),((87,(102357241,6697414)),4,1)]
private def o6q12x115 : List Note := [((65,(84,47868687)),1,0),((74,(9831770,31894208)),2,0),((77,(83,48605858)),3,0),((87,(102357241,6697414)),4,1)]
private def o6q12x116 : List Note := [((65,(84,47868687)),1,0),((74,(9831770,31894208)),2,0),((77,(83,39307140)),3,0),((87,(102357241,6697414)),4,3)]
private def o6q12x117 : List Note := [((65,(84,43303072)),1,0),((74,(9831770,31894208)),2,0),((77,(83,39307140)),3,0),((87,(102357241,6697414)),4,1)]
private def o6q12x118 : List Note := [((65,(84,35981461)),1,0),((74,(9831770,31894208)),2,0),((77,(83,39307140)),3,0),((87,(102357241,6697414)),4,1)]
private def o6q12x119 : List Note := [((65,(84,35981461)),1,0),((74,(9831770,21827070)),2,0),((77,(83,39307140)),3,0),((87,(102357241,6697414)),4,2)]
private def o6q12x120 : List Note := [((65,(84,35981461)),1,0),((74,(9831770,21827070)),2,0),((77,(83,28064768)),3,0),((87,(102357241,6697414)),4,3)]
private def o6q12x121 : List Note := [((65,(84,13462217)),1,0),((74,(9831770,21827070)),2,0),((77,(83,28064768)),3,0),((87,(102357241,6697414)),4,1)]
private def o6q12x122 : List Note := [((65,(84,13462217)),1,0),((74,(9831770,9689903)),2,0),((77,(83,28064768)),3,0),((87,(102357241,6697414)),4,2)]
private def o6q12x123 : List Note := [((65,(84,13462217)),1,0),((74,(9831770,9689903)),2,0),((77,(83,23397945)),3,0),((87,(102357241,6697414)),4,3)]
private def o6q12x124 : List Note := [((65,(84,13462217)),1,0),((74,(9831770,9689903)),2,0),((77,(83,1560619)),3,0),((87,(102357241,6697414)),4,3)]
private def o6q12x125 : List Note := [((65,(84,13462217)),1,0),((74,(9831770,6697414)),2,0),((77,(83,1560619)),3,0),((87,(102357241,6697414)),4,2)]
private def o6q12x126 : List Note := [((65,(84,13462217)),1,0),((77,(83,1560619)),3,0),((87,(102357241,6697414)),4,2)]
private def o6q12x127 : List Note := [((65,(84,11375694)),1,0),((77,(83,1560619)),2,0),((87,(102357241,6697414)),3,1)]
private def o6q12x128 : List Note := [((65,(84,7100364)),1,0),((77,(83,1560619)),2,0),((87,(102357241,6697414)),3,1)]
private def o6q12x129 : List Note := [((65,(84,3802919)),1,0),((77,(83,1560619)),2,0),((87,(102357241,6697414)),3,1)]
private def o6q12x130 : List Note := [((77,(83,1560619)),2,0),((87,(102357241,6697414)),3,1)]
private def o6q12x131 : List Note := [((87,(102357241,6697414)),2,1)]
def plan6q12 : List Round := [(10,o6q12x0),(61,o6q12x1),(119,o6q12x2),(348,o6q12x3),(543,o6q12x4),(1166,o6q12x5),(2947,o6q12x6),(3848,o6q12x7),(7809,o6q12x8),(11774,o6q12x9),(14245,o6q12x10),(20332,o6q12x11),(32877,o6q12x12),(50489,o6q12x13),(57691,o6q12x14),(83963,o6q12x15),(105882,o6q12x16),(118326,o6q12x17),(162292,o6q12x18),(197743,o6q12x19),(261426,o6q12x20),(368872,o6q12x21),(433585,o6q12x22),(468962,o6q12x23),(546165,o6q12x24),(588159,o6q12x25),(679364,o6q12x26),(1083936,o6q12x27),(1227083,o6q12x28),(1467814,o6q12x29),(1555421,o6q12x30),(2053685,o6q12x31),(2166190,o6q12x32),(2531555,o6q12x33),(2941299,o6q12x34),(3240818,o6q12x35),(3732271,o6q12x36),(4277607,o6q12x37),(4472013,o6q12x38),(5545264,o6q12x39),(5781200,o6q12x40),(6275577,o6q12x41),(6534330,o6q12x42),(8258831,o6q12x43),(10304056,o6q12x44),(11063491,o6q12x45),(11458577,o6q12x46),(12280398,o6q12x47),(13595036,o6q12x48),(14055844,o6q12x49),(16538025,o6q12x50),(18176960,o6q12x51),(19934794,o6q12x52),(21817143,o6q12x53),(22473252,o6q12x54),(24530581,o6q12x55),(25978498,o6q12x56),(26726033,o6q12x57),(30708545,o6q12x58),(37011975,o6q12x59),(38978966,o6q12x60),(39991354,o6q12x61),(42075163,o6q12x62),(50015053,o6q12x63),(53741324,o6q12x64),(60409697,o6q12x65),(61814515,o6q12x66),(64697512,o6q12x67),(69209634,o6q12x68),(75588028,o6q12x69),(80653661,o6q12x70),(85969737,o6q12x71),(89656928,o6q12x72),(95408521,o6q12x73),(103502487,o6q12x74),(107737340,o6q12x75),(116595554,o6q12x76),(128423603,o6q12x77),(130893217,o6q12x78),(143779788,o6q12x79),(146467188,o6q12x80),(154755766,o6q12x81),(160473625,o6q12x82),(169345680,o6q12x83),(181741270,o6q12x84),(188188231,o6q12x85),(191475284,o6q12x86),(198178383,o6q12x87),(219346552,o6q12x88),(234371394,o6q12x89),(242166869,o6q12x90),(258339575,o6q12x91),(266723142,o6q12x92),(279679019,o6q12x93),(307000902,o6q12x94),(311742141,o6q12x95),(356925699,o6q12x96),(373025107,o6q12x97),(401060175,o6q12x98),(418622279,o6q12x99),(436754938,o6q12x100),(442928057,o6q12x101),(461840496,o6q12x102),(494699149,o6q12x103),(515237580,o6q12x104),(536408990,o6q12x105),(543609010,o6q12x106),(565644440,o6q12x107),(588343089,o6q12x108),(603850478,o6q12x109),(611718133,o6q12x110),(660550758,o6q12x111),(703429984,o6q12x112),(712250315,o6q12x113),(730139562,o6q12x114),(757602647,o6q12x115),(785833279,o6q12x116),(795416501,o6q12x117),(854769496,o6q12x118),(875272801,o6q12x119),(906716613,o6q12x120),(949950439,o6q12x121),(1006145595,o6q12x122),(1052867449,o6q12x123),(1113536148,o6q12x124),(1163928766,o6q12x125),(1202831123,o6q12x126),(1242700611,o6q12x127),(1269825410,o6q12x128),(1325404700,o6q12x129),(1368271485,o6q12x130),(1397421386,o6q12x131)]
end PrimeFourthUniversal.Cross.Net.Local

namespace PrimeFourthUniversal.Cross.Net.Local
private def o71q12x0 : List Note := [((0,(0,1)),1,0),((23,(0,1)),0,1)]
private def o71q12x1 : List Note := [((0,(0,1)),1,0),((13,(1,4)),0,0),((14,(1,4)),0,0),((15,(1,4)),0,0),((16,(1,4)),0,0),((17,(1,4)),0,0),((18,(1,4)),0,0),((19,(1,4)),0,0),((20,(1,4)),0,0),((21,(1,4)),0,0),((22,(1,4)),0,1),((23,(0,4)),2,0),((24,(0,4)),0,0),((25,(0,4)),0,0),((32,(5,1)),0,2)]
private def o71q12x2 : List Note := [((0,(0,1)),1,0),((13,(1,9)),2,0),((14,(1,9)),3,0),((15,(1,9)),4,1),((16,(1,8)),5,0),((17,(1,8)),6,0),((18,(1,8)),7,0),((19,(1,8)),8,0),((20,(1,8)),9,0),((21,(1,8)),10,0),((22,(1,8)),11,0),((23,(0,9)),12,0),((24,(0,9)),13,0),((25,(0,9)),14,0),((26,(6,8)),0,13),((27,(6,8)),0,14),((28,(6,8)),0,2),((29,(6,8)),0,3),((30,(6,8)),0,4),((31,(6,8)),0,5),((32,(5,9)),15,6),((33,(5,9)),0,7),((34,(5,9)),0,8),((35,(5,9)),0,9),((36,(5,9)),0,10),((37,(5,9)),0,11),((38,(5,8)),0,12),((47,(14,1)),0,15)]
private def o71q12x3 : List Note := [((13,(1,26)),2,0),((14,(1,26)),3,0),((15,(1,26)),4,0),((16,(1,26)),5,0),((17,(1,26)),6,0),((18,(1,26)),7,0),((19,(1,26)),8,0),((20,(1,26)),9,0),((21,(1,26)),10,0),((22,(1,26)),11,0),((23,(0,27)),12,1),((24,(0,26)),13,0),((25,(0,26)),14,0),((26,(6,30)),15,5),((27,(6,30)),16,6),((28,(6,30)),17,7),((29,(6,30)),18,8),((30,(6,30)),19,9),((31,(6,30)),20,10),((32,(5,31)),21,11),((33,(5,31)),22,12),((34,(5,31)),23,13),((35,(5,31)),24,14),((36,(5,31)),25,2),((37,(5,31)),26,3),((38,(5,31)),27,4),((39,(15,26)),0,18),((40,(15,26)),0,19),((41,(15,26)),0,20),((42,(15,26)),0,21),((43,(15,26)),0,22),((44,(15,26)),0,23),((45,(15,26)),0,24),((46,(15,26)),0,25),((47,(14,27)),28,26),((48,(14,26)),0,27),((49,(14,26)),0,15),((50,(14,26)),0,16),((51,(14,26)),0,17),((57,(41,1)),0,28)]
private def o71q12x4 : List Note := [((17,(1,41)),5,0),((18,(1,41)),6,0),((20,(1,41)),8,0),((21,(1,41)),9,0),((26,(6,63)),14,4),((27,(6,63)),15,5),((28,(6,63)),16,6),((29,(6,63)),17,7),((30,(6,63)),18,8),((31,(6,63)),19,9),((32,(5,64)),20,10),((33,(5,64)),21,11),((34,(5,63)),22,12),((35,(5,63)),23,13),((36,(5,63)),24,1),((37,(5,63)),25,2),((38,(5,63)),26,3),((39,(15,63)),27,17),((40,(15,63)),28,18),((41,(15,63)),29,19),((42,(15,63)),30,20),((43,(15,63)),31,21),((44,(15,63)),32,22),((45,(15,63)),33,23),((46,(15,63)),34,24),((47,(14,64)),35,25),((48,(14,64)),36,26),((49,(14,63)),37,14),((50,(14,63)),38,15),((51,(14,63)),39,16),((52,(42,41)),0,30),((53,(42,41)),0,31),((54,(42,41)),0,32),((55,(42,41)),0,33),((56,(42,41)),0,34),((57,(41,42)),40,35),((58,(41,41)),0,36),((59,(41,41)),0,37),((60,(41,41)),0,38),((61,(41,41)),0,39),((62,(41,41)),0,27),((63,(41,41)),0,28),((64,(41,41)),0,29),((67,(83,1)),0,40)]
private def o71q12x5 : List Note := [((26,(6,126)),5,1),((27,(6,126)),6,2),((29,(6,126)),8,3),((30,(6,126)),9,4),((39,(15,144)),18,9),((40,(15,144)),19,10),((41,(15,144)),20,11),((42,(15,144)),21,12),((43,(15,143)),22,13),((44,(15,143)),23,14),((45,(15,143)),24,15),((46,(15,143)),25,16),((47,(14,144)),26,17),((48,(14,144)),27,5),((49,(14,144)),28,6),((50,(14,144)),29,7),((51,(14,144)),30,8),((52,(42,126)),31,22),((53,(42,126)),32,23),((54,(42,126)),33,24),((55,(42,126)),34,25),((56,(42,126)),35,26),((57,(41,127)),36,27),((58,(41,126)),37,28),((59,(41,126)),38,29),((60,(41,126)),39,30),((61,(41,126)),40,18),((62,(41,126)),41,19),((63,(41,126)),42,20),((64,(41,126)),43,21),((65,(84,89)),0,35),((66,(84,89)),0,36),((67,(83,89)),44,37),((68,(83,89)),0,38),((69,(83,89)),0,39),((70,(83,89)),0,40),((71,(83,89)),0,41),((72,(83,89)),0,42),((73,(83,89)),0,43),((74,(83,89)),0,31),((75,(83,89)),0,32),((76,(83,89)),0,33),((77,(83,89)),0,34),((89,(172,1)),0,44)]
private def o71q12x6 : List Note := [((39,(15,344)),5,4),((48,(14,344)),14,1),((49,(14,344)),15,2),((51,(14,344)),17,3),((52,(42,343)),18,9),((53,(42,343)),19,10),((54,(42,343)),20,11),((55,(42,343)),21,12),((56,(42,343)),22,13),((57,(41,344)),23,14),((58,(41,344)),24,15),((59,(41,344)),25,16),((60,(41,344)),26,17),((61,(41,344)),27,5),((62,(41,344)),28,6),((63,(41,344)),29,7),((64,(41,344)),30,8),((65,(84,311)),31,22),((66,(84,311)),32,23),((67,(83,311)),33,24),((68,(83,311)),34,25),((69,(83,311)),35,26),((70,(83,311)),36,27),((71,(83,311)),37,28),((72,(83,311)),38,29),((73,(83,311)),39,30),((74,(83,311)),40,18),((75,(83,311)),41,19),((76,(83,311)),42,20),((77,(83,311)),43,21),((78,(173,226)),0,35),((79,(173,226)),0,36),((80,(173,226)),0,37),((81,(173,226)),0,38),((82,(173,226)),0,39),((83,(173,226)),0,40),((84,(173,226)),0,41),((85,(173,226)),0,42),((86,(173,226)),0,43),((87,(173,226)),0,31),((88,(173,226)),0,32),((89,(172,226)),44,33),((90,(172,226)),0,34),((98,(399,1)),0,44)]
private def o71q12x7 : List Note := [((52,(42,613)),5,1),((61,(41,613)),14,2),((62,(41,613)),15,3),((64,(41,613)),17,4),((65,(84,597)),18,5),((66,(84,597)),19,6),((67,(83,598)),20,7),((68,(83,598)),21,8),((69,(83,598)),22,9),((70,(83,598)),23,10),((71,(83,598)),24,11),((72,(83,598)),25,12),((73,(83,598)),26,13),((74,(83,598)),27,14),((75,(83,598)),28,15),((76,(83,598)),29,16),((77,(83,598)),30,17),((78,(173,518)),31,18),((79,(173,518)),32,19),((80,(173,517)),33,20),((81,(173,517)),34,21),((82,(173,517)),35,22),((83,(173,517)),36,23),((84,(173,517)),37,24),((85,(173,517)),38,25),((86,(173,517)),39,26),((87,(173,517)),40,27),((88,(173,517)),41,28),((89,(172,518)),42,29),((90,(172,518)),43,30),((91,(400,295)),0,31),((92,(400,295)),0,32),((93,(400,295)),0,33),((94,(400,295)),0,34),((95,(400,295)),0,35),((96,(400,295)),0,36),((97,(400,295)),0,37),((98,(399,296)),44,38),((99,(399,296)),0,39),((100,(399,296)),0,40),((101,(399,296)),0,41),((102,(399,295)),0,42),((103,(399,295)),0,43),((111,(695,1)),0,44)]
private def o71q12x8 : List Note := [((70,(83,1172)),10,2),((71,(83,1172)),11,3),((73,(83,1172)),13,4),((74,(83,1172)),14,1),((78,(173,1109)),18,9),((79,(173,1109)),19,10),((80,(173,1109)),20,11),((81,(173,1109)),21,12),((82,(173,1109)),22,13),((83,(173,1109)),23,14),((84,(173,1109)),24,15),((85,(173,1109)),25,16),((86,(173,1109)),26,17),((87,(173,1108)),27,5),((88,(173,1108)),28,6),((89,(172,1109)),29,7),((90,(172,1109)),30,8),((91,(400,891)),31,22),((92,(400,891)),32,23),((93,(400,891)),33,24),((94,(400,891)),34,25),((95,(400,891)),35,26),((96,(400,891)),36,27),((97,(400,891)),37,28),((98,(399,892)),38,29),((99,(399,892)),39,30),((100,(399,892)),40,18),((101,(399,892)),41,19),((102,(399,891)),42,20),((103,(399,891)),43,21),((104,(696,600)),0,35),((105,(696,600)),0,36),((106,(696,600)),0,37),((107,(696,600)),0,38),((108,(696,600)),0,39),((109,(696,600)),0,40),((110,(696,600)),0,41),((111,(695,600)),44,42),((112,(695,600)),0,43),((113,(695,600)),0,31),((114,(695,600)),0,32),((115,(695,600)),0,33),((116,(695,600)),0,34),((120,(1296,1)),0,44)]
private def o71q12x9 : List Note := [((79,(173,1988)),6,1),((80,(173,1988)),7,2),((82,(173,1988)),9,3),((83,(173,1988)),10,4),((91,(400,1788)),18,9),((92,(400,1788)),19,10),((93,(400,1788)),20,11),((94,(400,1788)),21,12),((95,(400,1788)),22,13),((96,(400,1787)),23,14),((97,(400,1787)),24,15),((98,(399,1788)),25,16),((99,(399,1788)),26,17),((100,(399,1788)),27,5),((101,(399,1788)),28,6),((102,(399,1788)),29,7),((103,(399,1788)),30,8),((104,(696,1501)),31,22),((105,(696,1501)),32,23),((106,(696,1501)),33,24),((107,(696,1501)),34,25),((108,(696,1501)),35,26),((109,(696,1501)),36,27),((110,(696,1501)),37,28),((111,(695,1501)),38,29),((112,(695,1501)),39,30),((113,(695,1501)),40,18),((114,(695,1501)),41,19),((115,(695,1501)),42,20),((116,(695,1501)),43,21),((117,(1297,905)),0,35),((118,(1297,905)),0,36),((119,(1297,905)),0,37),((120,(1296,905)),44,38),((121,(1296,905)),0,39),((122,(1296,905)),0,40),((123,(1296,905)),0,41),((124,(1296,905)),0,42),((125,(1296,905)),0,43),((126,(1296,905)),0,31),((127,(1296,905)),0,32),((128,(1296,905)),0,33),((129,(1296,905)),0,34),((142,(2201,1)),0,44)]
private def o71q12x10 : List Note := [((92,(400,2857)),6,3),((93,(400,2857)),7,4),((102,(399,2857)),16,1),((103,(399,2857)),17,2),((104,(696,2588)),18,8),((105,(696,2588)),19,9),((106,(696,2587)),20,10),((107,(696,2587)),21,11),((108,(696,2587)),22,12),((109,(696,2587)),23,13),((110,(696,2587)),24,14),((111,(695,2588)),25,15),((112,(695,2588)),26,16),((113,(695,2588)),27,17),((114,(695,2588)),28,5),((115,(695,2588)),29,6),((116,(695,2588)),30,7),((117,(1297,1996)),31,21),((118,(1297,1996)),32,22),((119,(1297,1996)),33,23),((120,(1296,1997)),34,24),((121,(1296,1996)),35,25),((122,(1296,1996)),36,26),((123,(1296,1996)),37,27),((124,(1296,1996)),38,28),((125,(1296,1996)),39,29),((126,(1296,1996)),40,30),((127,(1296,1996)),41,18),((128,(1296,1996)),42,19),((129,(1296,1996)),43,20),((130,(2202,1095)),0,34),((131,(2202,1095)),0,35),((132,(2202,1095)),0,36),((133,(2202,1095)),0,37),((134,(2202,1095)),0,38),((135,(2202,1095)),0,39),((136,(2202,1095)),0,40),((137,(2202,1095)),0,41),((138,(2202,1095)),0,42),((139,(2202,1095)),0,43),((140,(2202,1095)),0,31),((141,(2202,1095)),0,32),((142,(2201,1096)),44,33),((152,(3297,1)),0,44)]
private def o71q12x11 : List Note := [((105,(696,4125)),6,1),((106,(696,4125)),7,2),((115,(695,4125)),16,3),((116,(695,4125)),17,4),((117,(1297,3551)),18,5),((118,(1297,3551)),19,6),((119,(1297,3550)),20,7),((120,(1296,3551)),21,8),((121,(1296,3551)),22,9),((122,(1296,3551)),23,10),((123,(1296,3551)),24,11),((124,(1296,3551)),25,12),((125,(1296,3551)),26,13),((126,(1296,3551)),27,14),((127,(1296,3551)),28,15),((128,(1296,3551)),29,16),((129,(1296,3551)),30,17),((130,(2202,2655)),31,18),((131,(2202,2655)),32,19),((132,(2202,2655)),33,20),((133,(2202,2655)),34,21),((134,(2202,2654)),35,22),((135,(2202,2654)),36,23),((136,(2202,2654)),37,24),((137,(2202,2654)),38,25),((138,(2202,2654)),39,26),((139,(2202,2654)),40,27),((140,(2202,2654)),41,28),((141,(2202,2654)),42,29),((142,(2201,2655)),43,30),((143,(3298,1563)),0,31),((144,(3298,1563)),0,32),((145,(3298,1563)),0,33),((146,(3298,1563)),0,34),((147,(3298,1563)),0,35),((148,(3298,1563)),0,36),((149,(3298,1563)),0,37),((150,(3298,1563)),0,38),((151,(3298,1563)),0,39),((152,(3297,1564)),44,40),((153,(3297,1564)),0,41),((154,(3297,1564)),0,42),((155,(3297,1564)),0,43),((165,(4861,1)),0,44)]
private def o71q12x12 : List Note := [((118,(1297,6053)),6,1),((119,(1297,6053)),7,2),((128,(1296,6053)),16,3),((129,(1296,6053)),17,4),((130,(2202,5175)),18,5),((131,(2202,5175)),19,6),((132,(2202,5174)),20,7),((133,(2202,5174)),21,8),((134,(2202,5174)),22,9),((135,(2202,5174)),23,10),((136,(2202,5174)),24,11),((137,(2202,5174)),25,12),((138,(2202,5174)),26,13),((139,(2202,5174)),27,14),((140,(2202,5174)),28,15),((141,(2202,5174)),29,16),((142,(2201,5175)),30,17),((143,(3298,4088)),31,18),((144,(3298,4088)),32,19),((145,(3298,4088)),33,20),((146,(3298,4088)),34,21),((147,(3298,4087)),35,22),((148,(3298,4087)),36,23),((149,(3298,4087)),37,24),((150,(3298,4087)),38,25),((151,(3298,4087)),39,26),((152,(3297,4088)),40,27),((153,(3297,4088)),41,28),((154,(3297,4088)),42,29),((155,(3297,4088)),43,30),((156,(4862,2528)),0,31),((157,(4862,2528)),0,32),((158,(4862,2528)),0,33),((159,(4862,2528)),0,34),((160,(4862,2528)),0,35),((161,(4862,2528)),0,36),((162,(4862,2528)),0,37),((163,(4862,2528)),0,38),((164,(4862,2528)),0,39),((165,(4861,2529)),44,40),((166,(4861,2529)),0,41),((167,(4861,2529)),0,42),((168,(4861,2529)),0,43),((178,(7390,1)),0,44)]
private def o71q12x13 : List Note := [((138,(2202,9031)),13,3),((139,(2202,9031)),14,4),((141,(2202,9031)),16,1),((142,(2201,9032)),17,2),((143,(3298,7962)),18,8),((144,(3298,7962)),19,9),((145,(3298,7962)),20,10),((146,(3298,7962)),21,11),((147,(3298,7962)),22,12),((148,(3298,7962)),23,13),((149,(3298,7962)),24,14),((150,(3298,7962)),25,15),((151,(3298,7962)),26,16),((152,(3297,7963)),27,17),((153,(3297,7963)),28,5),((154,(3297,7963)),29,6),((155,(3297,7962)),30,7),((156,(4862,6408)),31,21),((157,(4862,6407)),32,22),((158,(4862,6407)),33,23),((159,(4862,6407)),34,24),((160,(4862,6407)),35,25),((161,(4862,6407)),36,26),((162,(4862,6407)),37,27),((163,(4862,6407)),38,28),((164,(4862,6407)),39,29),((165,(4861,6408)),40,30),((166,(4861,6408)),41,18),((167,(4861,6408)),42,19),((168,(4861,6408)),43,20),((169,(7391,3883)),0,34),((170,(7391,3883)),0,35),((171,(7391,3883)),0,36),((172,(7391,3883)),0,37),((173,(7391,3883)),0,38),((174,(7391,3883)),0,39),((175,(7391,3883)),0,40),((176,(7391,3883)),0,41),((177,(7391,3883)),0,42),((178,(7390,3884)),44,43),((179,(7390,3883)),0,31),((180,(7390,3883)),0,32),((181,(7390,3883)),0,33),((188,(11274,1)),0,44)]
private def o71q12x14 : List Note := [((148,(3298,12373)),10,1),((149,(3298,12373)),11,2),((151,(3298,12373)),13,3),((152,(3297,12374)),14,4),((156,(4862,10836)),18,8),((157,(4862,10836)),19,9),((158,(4862,10836)),20,10),((159,(4862,10836)),21,11),((160,(4862,10836)),22,12),((161,(4862,10836)),23,13),((162,(4862,10836)),24,14),((163,(4862,10836)),25,15),((164,(4862,10836)),26,16),((165,(4861,10836)),27,17),((166,(4861,10836)),28,5),((167,(4861,10836)),29,6),((168,(4861,10836)),30,7),((169,(7391,8316)),31,21),((170,(7391,8316)),32,22),((171,(7391,8316)),33,23),((172,(7391,8316)),34,24),((173,(7391,8316)),35,25),((174,(7391,8316)),36,26),((175,(7391,8316)),37,27),((176,(7391,8316)),38,28),((177,(7391,8316)),39,29),((178,(7390,8317)),40,30),((179,(7390,8317)),41,18),((180,(7390,8316)),42,19),((181,(7390,8316)),43,20),((182,(11275,4437)),0,34),((183,(11275,4437)),0,35),((184,(11275,4437)),0,36),((185,(11275,4437)),0,37),((186,(11275,4437)),0,38),((187,(11275,4437)),0,39),((188,(11274,4438)),44,40),((189,(11274,4437)),0,41),((190,(11274,4437)),0,42),((191,(11274,4437)),0,43),((192,(11274,4437)),0,31),((193,(11274,4437)),0,32),((194,(11274,4437)),0,33),((198,(15712,1)),0,44)]
private def o71q12x15 : List Note := [((157,(4862,17268)),6,1),((158,(4862,17268)),7,2),((160,(4862,17268)),9,3),((161,(4862,17268)),10,4),((169,(7391,14766)),18,9),((170,(7391,14766)),19,10),((171,(7391,14766)),20,11),((172,(7391,14766)),21,12),((173,(7391,14766)),22,13),((174,(7391,14765)),23,14),((175,(7391,14765)),24,15),((176,(7391,14765)),25,16),((177,(7391,14765)),26,17),((178,(7390,14766)),27,5),((179,(7390,14766)),28,6),((180,(7390,14766)),29,7),((181,(7390,14766)),30,8),((182,(11275,10891)),31,22),((183,(11275,10891)),32,23),((184,(11275,10891)),33,24),((185,(11275,10891)),34,25),((186,(11275,10891)),35,26),((187,(11275,10891)),36,27),((188,(11274,10892)),37,28),((189,(11274,10891)),38,29),((190,(11274,10891)),39,30),((191,(11274,10891)),40,18),((192,(11274,10891)),41,19),((193,(11274,10891)),42,20),((194,(11274,10891)),43,21),((195,(15713,6458)),0,35),((196,(15713,6458)),0,36),((197,(15713,6458)),0,37),((198,(15712,6458)),44,38),((199,(15712,6458)),0,39),((200,(15712,6458)),0,40),((201,(15712,6458)),0,41),((202,(15712,6458)),0,42),((203,(15712,6458)),0,43),((204,(15712,6458)),0,31),((205,(15712,6458)),0,32),((206,(15712,6458)),0,33),((207,(15712,6458)),0,34),((220,(22170,1)),0,44)]
private def o71q12x16 : List Note := [((170,(7391,22884)),6,3),((171,(7391,22884)),7,4),((180,(7390,22884)),16,1),((181,(7390,22884)),17,2),((182,(11275,19027)),18,8),((183,(11275,19027)),19,9),((184,(11275,19026)),20,10),((185,(11275,19026)),21,11),((186,(11275,19026)),22,12),((187,(11275,19026)),23,13),((188,(11274,19027)),24,14),((189,(11274,19027)),25,15),((190,(11274,19027)),26,16),((191,(11274,19027)),27,17),((192,(11274,19027)),28,5),((193,(11274,19027)),29,6),((194,(11274,19027)),30,7),((195,(15713,14598)),31,21),((196,(15713,14598)),32,22),((197,(15713,14598)),33,23),((198,(15712,14599)),34,24),((199,(15712,14598)),35,25),((200,(15712,14598)),36,26),((201,(15712,14598)),37,27),((202,(15712,14598)),38,28),((203,(15712,14598)),39,29),((204,(15712,14598)),40,30),((205,(15712,14598)),41,18),((206,(15712,14598)),42,19),((207,(15712,14598)),43,20),((208,(22171,8144)),0,34),((209,(22171,8144)),0,35),((210,(22171,8144)),0,36),((211,(22171,8144)),0,37),((212,(22171,8144)),0,38),((213,(22171,8144)),0,39),((214,(22171,8144)),0,40),((215,(22171,8144)),0,41),((216,(22171,8144)),0,42),((217,(22171,8144)),0,43),((218,(22171,8144)),0,31),((219,(22171,8144)),0,32),((220,(22170,8145)),44,33),((230,(30315,1)),0,44)]
private def o71q12x17 : List Note := [((183,(11275,28102)),6,1),((184,(11275,28102)),7,2),((193,(11274,28102)),16,3),((194,(11274,28102)),17,4),((195,(15713,23691)),18,5),((196,(15713,23691)),19,6),((197,(15713,23690)),20,7),((198,(15712,23691)),21,8),((199,(15712,23691)),22,9),((200,(15712,23691)),23,10),((201,(15712,23691)),24,11),((202,(15712,23691)),25,12),((203,(15712,23691)),26,13),((204,(15712,23691)),27,14),((205,(15712,23691)),28,15),((206,(15712,23691)),29,16),((207,(15712,23691)),30,17),((208,(22171,17242)),31,18),((209,(22171,17242)),32,19),((210,(22171,17242)),33,20),((211,(22171,17242)),34,21),((212,(22171,17241)),35,22),((213,(22171,17241)),36,23),((214,(22171,17241)),37,24),((215,(22171,17241)),38,25),((216,(22171,17241)),39,26),((217,(22171,17241)),40,27),((218,(22171,17241)),41,28),((219,(22171,17241)),42,29),((220,(22170,17242)),43,30),((221,(30316,9101)),0,31),((222,(30316,9101)),0,32),((223,(30316,9101)),0,33),((224,(30316,9101)),0,34),((225,(30316,9101)),0,35),((226,(30316,9101)),0,36),((227,(30316,9101)),0,37),((228,(30316,9101)),0,38),((229,(30316,9101)),0,39),((230,(30315,9102)),44,40),((231,(30315,9102)),0,41),((232,(30315,9102)),0,42),((233,(30315,9102)),0,43),((243,(39417,1)),0,44)]
private def o71q12x18 : List Note := [((196,(15713,36148)),6,1),((197,(15713,36148)),7,2),((206,(15712,36148)),16,3),((207,(15712,36148)),17,4),((208,(22171,29717)),18,5),((209,(22171,29717)),19,6),((210,(22171,29716)),20,7),((211,(22171,29716)),21,8),((212,(22171,29716)),22,9),((213,(22171,29716)),23,10),((214,(22171,29716)),24,11),((215,(22171,29716)),25,12),((216,(22171,29716)),26,13),((217,(22171,29716)),27,14),((218,(22171,29716)),28,15),((219,(22171,29716)),29,16),((220,(22170,29717)),30,17),((221,(30316,21581)),31,18),((222,(30316,21581)),32,19),((223,(30316,21581)),33,20),((224,(30316,21581)),34,21),((225,(30316,21580)),35,22),((226,(30316,21580)),36,23),((227,(30316,21580)),37,24),((228,(30316,21580)),38,25),((229,(30316,21580)),39,26),((230,(30315,21581)),40,27),((231,(30315,21581)),41,28),((232,(30315,21581)),42,29),((233,(30315,21581)),43,30),((234,(39418,12483)),0,31),((235,(39418,12483)),0,32),((236,(39418,12483)),0,33),((237,(39418,12483)),0,34),((238,(39418,12483)),0,35),((239,(39418,12483)),0,36),((240,(39418,12483)),0,37),((241,(39418,12483)),0,38),((242,(39418,12483)),0,39),((243,(39417,12484)),44,40),((244,(39417,12484)),0,41),((245,(39417,12484)),0,42),((246,(39417,12484)),0,43),((256,(51901,1)),0,44)]
private def o71q12x19 : List Note := [((209,(22171,44901)),6,1),((210,(22171,44901)),7,2),((219,(22171,44900)),16,3),((220,(22170,44901)),17,4),((221,(30316,36783)),18,5),((222,(30316,36783)),19,6),((223,(30316,36782)),20,7),((224,(30316,36782)),21,8),((225,(30316,36782)),22,9),((226,(30316,36782)),23,10),((227,(30316,36782)),24,11),((228,(30316,36782)),25,12),((229,(30316,36782)),26,13),((230,(30315,36783)),27,14),((231,(30315,36783)),28,15),((232,(30315,36783)),29,16),((233,(30315,36783)),30,17),((234,(39418,27690)),31,18),((235,(39418,27690)),32,19),((236,(39418,27690)),33,20),((237,(39418,27690)),34,21),((238,(39418,27689)),35,22),((239,(39418,27689)),36,23),((240,(39418,27689)),37,24),((241,(39418,27689)),38,25),((242,(39418,27689)),39,26),((243,(39417,27690)),40,27),((244,(39417,27690)),41,28),((245,(39417,27690)),42,29),((246,(39417,27690)),43,30),((247,(51902,15210)),0,31),((248,(51902,15210)),0,32),((249,(51902,15210)),0,33),((250,(51902,15210)),0,34),((251,(51902,15210)),0,35),((252,(51902,15210)),0,36),((253,(51902,15210)),0,37),((254,(51902,15210)),0,38),((255,(51902,15210)),0,39),((256,(51901,15211)),44,40),((257,(51901,15211)),0,41),((258,(51901,15211)),0,42),((259,(51901,15211)),0,43),((269,(67112,1)),0,44)]
private def o71q12x20 : List Note := [((228,(30316,56865)),12,3),((229,(30316,56865)),13,4),((231,(30315,56866)),15,1),((232,(30315,56866)),16,2),((234,(39418,47790)),18,9),((235,(39418,47790)),19,10),((236,(39418,47790)),20,11),((237,(39418,47790)),21,12),((238,(39418,47790)),22,13),((239,(39418,47790)),23,14),((240,(39418,47790)),24,15),((241,(39418,47790)),25,16),((242,(39418,47790)),26,17),((243,(39417,47791)),27,5),((244,(39417,47791)),28,6),((245,(39417,47790)),29,7),((246,(39417,47790)),30,8),((247,(51902,35315)),31,22),((248,(51902,35315)),32,23),((249,(51902,35315)),33,24),((250,(51902,35315)),34,25),((251,(51902,35315)),35,26),((252,(51902,35315)),36,27),((253,(51902,35315)),37,28),((254,(51902,35315)),38,29),((255,(51902,35315)),39,30),((256,(51901,35316)),40,18),((257,(51901,35316)),41,19),((258,(51901,35316)),42,20),((259,(51901,35316)),43,21),((260,(67113,20109)),0,35),((261,(67113,20109)),0,36),((262,(67113,20109)),0,37),((263,(67113,20109)),0,38),((264,(67113,20109)),0,39),((265,(67113,20109)),0,40),((266,(67113,20109)),0,41),((267,(67113,20109)),0,42),((268,(67113,20109)),0,43),((269,(67112,20109)),44,31),((270,(67112,20109)),0,32),((271,(67112,20109)),0,33),((272,(67112,20109)),0,34),((278,(87222,1)),0,44)]
private def o71q12x21 : List Note := [((238,(39418,76138)),9,1),((239,(39418,76138)),10,2),((241,(39418,76138)),12,3),((242,(39418,76138)),13,4),((247,(51902,63681)),18,8),((248,(51902,63681)),19,9),((249,(51902,63681)),20,10),((250,(51902,63681)),21,11),((251,(51902,63681)),22,12),((252,(51902,63681)),23,13),((253,(51902,63681)),24,14),((254,(51902,63681)),25,15),((255,(51902,63680)),26,16),((256,(51901,63681)),27,17),((257,(51901,63681)),28,5),((258,(51901,63681)),29,6),((259,(51901,63681)),30,7),((260,(67113,48479)),31,21),((261,(67113,48479)),32,22),((262,(67113,48479)),33,23),((263,(67113,48479)),34,24),((264,(67113,48479)),35,25),((265,(67113,48479)),36,26),((266,(67113,48479)),37,27),((267,(67113,48479)),38,28),((268,(67113,48479)),39,29),((269,(67112,48480)),40,30),((270,(67112,48479)),41,18),((271,(67112,48479)),42,19),((272,(67112,48479)),43,20),((273,(87223,28374)),0,34),((274,(87223,28374)),0,35),((275,(87223,28374)),0,36),((276,(87223,28374)),0,37),((277,(87223,28374)),0,38),((278,(87222,28375)),44,39),((279,(87222,28374)),0,40),((280,(87222,28374)),0,41),((281,(87222,28374)),0,42),((282,(87222,28374)),0,43),((283,(87222,28374)),0,31),((284,(87222,28374)),0,32),((285,(87222,28374)),0,33),((288,(115597,1)),0,44)]
private def o71q12x22 : List Note := [((247,(51902,97007)),5,1),((248,(51902,97007)),6,2),((250,(51902,97007)),8,3),((251,(51902,97007)),9,4),((260,(67113,81823)),18,9),((261,(67113,81823)),19,10),((262,(67113,81823)),20,11),((263,(67113,81823)),21,12),((264,(67113,81822)),22,13),((265,(67113,81822)),23,14),((266,(67113,81822)),24,15),((267,(67113,81822)),25,16),((268,(67113,81822)),26,17),((269,(67112,81823)),27,5),((270,(67112,81823)),28,6),((271,(67112,81823)),29,7),((272,(67112,81823)),30,8),((273,(87223,61722)),31,22),((274,(87223,61722)),32,23),((275,(87223,61722)),33,24),((276,(87223,61722)),34,25),((277,(87223,61722)),35,26),((278,(87222,61723)),36,27),((279,(87222,61722)),37,28),((280,(87222,61722)),38,29),((281,(87222,61722)),39,30),((282,(87222,61722)),40,18),((283,(87222,61722)),41,19),((284,(87222,61722)),42,20),((285,(87222,61722)),43,21),((286,(115598,33352)),0,35),((287,(115598,33352)),0,36),((288,(115597,33352)),44,37),((289,(115597,33352)),0,38),((290,(115597,33352)),0,39),((291,(115597,33352)),0,40),((292,(115597,33352)),0,41),((293,(115597,33352)),0,42),((294,(115597,33352)),0,43),((295,(115597,33352)),0,31),((296,(115597,33352)),0,32),((297,(115597,33352)),0,33),((298,(115597,33352)),0,34),((310,(148949,1)),0,44)]
private def o71q12x23 : List Note := [((260,(67113,117870)),5,1),((261,(67113,117870)),6,2),((263,(67113,117870)),8,3),((264,(67113,117870)),9,4),((273,(87223,97787)),18,5),((274,(87223,97787)),19,6),((275,(87223,97787)),20,7),((276,(87223,97787)),21,8),((277,(87223,97786)),22,9),((278,(87222,97787)),23,10),((279,(87222,97787)),24,11),((280,(87222,97787)),25,12),((281,(87222,97787)),26,13),((282,(87222,97787)),27,14),((283,(87222,97787)),28,15),((284,(87222,97787)),29,16),((285,(87222,97787)),30,17),((286,(115598,69421)),31,18),((287,(115598,69421)),32,19),((288,(115597,69422)),33,20),((289,(115597,69422)),34,21),((290,(115597,69422)),35,22),((291,(115597,69422)),36,23),((292,(115597,69421)),37,24),((293,(115597,69421)),38,25),((294,(115597,69421)),39,26),((295,(115597,69421)),40,27),((296,(115597,69421)),41,28),((297,(115597,69421)),42,29),((298,(115597,69421)),43,30),((299,(148950,36074)),0,31),((300,(148950,36074)),0,32),((301,(148950,36073)),0,33),((302,(148950,36073)),0,34),((303,(148950,36073)),0,35),((304,(148950,36073)),0,36),((305,(148950,36073)),0,37),((306,(148950,36073)),0,38),((307,(148950,36073)),0,39),((308,(148950,36073)),0,40),((309,(148950,36073)),0,41),((310,(148949,36074)),44,42),((311,(148949,36074)),0,43),((323,(185023,1)),0,44)]
private def o71q12x24 : List Note := [((273,(87223,139773)),5,4),((282,(87222,139773)),14,1),((283,(87222,139773)),15,2),((285,(87222,139773)),17,3),((286,(115598,111424)),18,9),((287,(115598,111424)),19,10),((288,(115597,111425)),20,11),((289,(115597,111425)),21,12),((290,(115597,111425)),22,13),((291,(115597,111425)),23,14),((292,(115597,111425)),24,15),((293,(115597,111425)),25,16),((294,(115597,111425)),26,17),((295,(115597,111425)),27,5),((296,(115597,111425)),28,6),((297,(115597,111425)),29,7),((298,(115597,111425)),30,8),((299,(148950,78082)),31,22),((300,(148950,78082)),32,23),((301,(148950,78081)),33,24),((302,(148950,78081)),34,25),((303,(148950,78081)),35,26),((304,(148950,78081)),36,27),((305,(148950,78081)),37,28),((306,(148950,78081)),38,29),((307,(148950,78081)),39,30),((308,(148950,78081)),40,18),((309,(148950,78081)),41,19),((310,(148949,78082)),42,20),((311,(148949,78082)),43,21),((312,(185024,42012)),0,35),((313,(185024,42012)),0,36),((314,(185024,42012)),0,37),((315,(185024,42012)),0,38),((316,(185024,42012)),0,39),((317,(185024,42012)),0,40),((318,(185024,42012)),0,41),((319,(185024,42012)),0,42),((320,(185024,42012)),0,43),((321,(185024,42012)),0,31),((322,(185024,42012)),0,32),((323,(185023,42012)),44,33),((324,(185023,42012)),0,34),((332,(227036,1)),0,44)]
private def o71q12x25 : List Note := [((286,(115598,156641)),5,1),((295,(115597,156641)),14,2),((296,(115597,156641)),15,3),((298,(115597,156641)),17,4),((299,(148950,123315)),18,5),((300,(148950,123315)),19,6),((301,(148950,123315)),20,7),((302,(148950,123315)),21,8),((303,(148950,123315)),22,9),((304,(148950,123315)),23,10),((305,(148950,123315)),24,11),((306,(148950,123315)),25,12),((307,(148950,123315)),26,13),((308,(148950,123315)),27,14),((309,(148950,123315)),28,15),((310,(148949,123316)),29,16),((311,(148949,123316)),30,17),((312,(185024,87251)),31,18),((313,(185024,87251)),32,19),((314,(185024,87250)),33,20),((315,(185024,87250)),34,21),((316,(185024,87250)),35,22),((317,(185024,87250)),36,23),((318,(185024,87250)),37,24),((319,(185024,87250)),38,25),((320,(185024,87250)),39,26),((321,(185024,87250)),40,27),((322,(185024,87250)),41,28),((323,(185023,87251)),42,29),((324,(185023,87251)),43,30),((325,(227037,45242)),0,31),((326,(227037,45242)),0,32),((327,(227037,45242)),0,33),((328,(227037,45242)),0,34),((329,(227037,45242)),0,35),((330,(227037,45242)),0,36),((331,(227037,45242)),0,37),((332,(227036,45243)),44,38),((333,(227036,45243)),0,39),((334,(227036,45243)),0,40),((335,(227036,45243)),0,41),((336,(227036,45242)),0,42),((337,(227036,45242)),0,43),((345,(272279,1)),0,44)]
private def o71q12x26 : List Note := [((305,(148950,175547)),11,2),((306,(148950,175547)),12,3),((308,(148950,175547)),14,4),((309,(148950,175547)),15,1),((312,(185024,139500)),18,8),((313,(185024,139500)),19,9),((314,(185024,139500)),20,10),((315,(185024,139500)),21,11),((316,(185024,139500)),22,12),((317,(185024,139500)),23,13),((318,(185024,139500)),24,14),((319,(185024,139500)),25,15),((320,(185024,139500)),26,16),((321,(185024,139500)),27,17),((322,(185024,139499)),28,5),((323,(185023,139500)),29,6),((324,(185023,139500)),30,7),((325,(227037,97496)),31,21),((326,(227037,97496)),32,22),((327,(227037,97496)),33,23),((328,(227037,97496)),34,24),((329,(227037,97496)),35,25),((330,(227037,97496)),36,26),((331,(227037,97496)),37,27),((332,(227036,97497)),38,28),((333,(227036,97497)),39,29),((334,(227036,97497)),40,30),((335,(227036,97497)),41,18),((336,(227036,97497)),42,19),((337,(227036,97496)),43,20),((338,(272280,52258)),0,34),((339,(272280,52258)),0,35),((340,(272280,52258)),0,36),((341,(272280,52258)),0,37),((342,(272280,52258)),0,38),((343,(272280,52258)),0,39),((344,(272280,52258)),0,40),((345,(272279,52259)),44,41),((346,(272279,52258)),0,42),((347,(272279,52258)),0,43),((348,(272279,52258)),0,31),((349,(272279,52258)),0,32),((350,(272279,52258)),0,33),((355,(324538,1)),0,44)]
private def o71q12x27 : List Note := [((314,(185024,222853)),7,1),((315,(185024,222853)),8,2),((317,(185024,222853)),10,3),((318,(185024,222853)),11,4),((325,(227037,180867)),18,9),((326,(227037,180867)),19,10),((327,(227037,180867)),20,11),((328,(227037,180867)),21,12),((329,(227037,180867)),22,13),((330,(227037,180867)),23,14),((331,(227037,180866)),24,15),((332,(227036,180867)),25,16),((333,(227036,180867)),26,17),((334,(227036,180867)),27,5),((335,(227036,180867)),28,6),((336,(227036,180867)),29,7),((337,(227036,180867)),30,8),((338,(272280,135633)),31,22),((339,(272280,135633)),32,23),((340,(272280,135633)),33,24),((341,(272280,135633)),34,25),((342,(272280,135633)),35,26),((343,(272280,135633)),36,27),((344,(272280,135633)),37,28),((345,(272279,135634)),38,29),((346,(272279,135633)),39,30),((347,(272279,135633)),40,18),((348,(272279,135633)),41,19),((349,(272279,135633)),42,20),((350,(272279,135633)),43,21),((351,(324539,83379)),0,35),((352,(324539,83379)),0,36),((353,(324539,83379)),0,37),((354,(324539,83379)),0,38),((355,(324538,83379)),44,39),((356,(324538,83379)),0,40),((357,(324538,83379)),0,41),((358,(324538,83379)),0,42),((359,(324538,83379)),0,43),((360,(324538,83379)),0,31),((361,(324538,83379)),0,32),((362,(324538,83379)),0,33),((363,(324538,83379)),0,34),((364,(407918,1)),0,44)]
private def o71q12x28 : List Note := [((327,(227037,275231)),7,1),((328,(227037,275231)),8,2),((330,(227037,275231)),10,3),((331,(227037,275231)),11,4),((338,(272280,230015)),18,5),((339,(272280,230015)),19,6),((340,(272280,230015)),20,7),((341,(272280,230015)),21,8),((342,(272280,230015)),22,9),((343,(272280,230015)),23,10),((344,(272280,230014)),24,11),((345,(272279,230015)),25,12),((346,(272279,230015)),26,13),((347,(272279,230015)),27,14),((348,(272279,230015)),28,15),((349,(272279,230015)),29,16),((350,(272279,230015)),30,17),((351,(324539,177765)),31,18),((352,(324539,177765)),32,19),((353,(324539,177765)),33,20),((354,(324539,177765)),34,21),((355,(324538,177766)),35,22),((356,(324538,177766)),36,23),((357,(324538,177766)),37,24),((358,(324538,177766)),38,25),((359,(324538,177765)),39,26),((360,(324538,177765)),40,27),((361,(324538,177765)),41,28),((362,(324538,177765)),42,29),((363,(324538,177765)),43,30),((364,(407918,94391)),44,31),((365,(407918,94391)),0,32),((366,(407918,94391)),0,33),((367,(407918,94391)),0,34),((368,(407918,94390)),0,35),((369,(407918,94390)),0,36),((370,(407918,94390)),0,37),((371,(407918,94390)),0,38),((372,(407918,94390)),0,39),((373,(407918,94390)),0,40),((374,(407918,94390)),0,41),((375,(407918,94390)),0,42),((376,(407918,94390)),0,43),((377,(502309,1)),0,44)]
private def o71q12x29 : List Note := [((338,(272280,342897)),5,2),((340,(272280,342897)),7,3),((341,(272280,342897)),8,4),((350,(272279,342897)),17,1),((351,(324539,290665)),18,8),((352,(324539,290665)),19,9),((353,(324539,290665)),20,10),((354,(324539,290664)),21,11),((355,(324538,290665)),22,12),((356,(324538,290665)),23,13),((357,(324538,290665)),24,14),((358,(324538,290665)),25,15),((359,(324538,290665)),26,16),((360,(324538,290665)),27,17),((361,(324538,290665)),28,5),((362,(324538,290665)),29,6),((363,(324538,290665)),30,7),((364,(407918,207295)),31,21),((365,(407918,207295)),32,22),((366,(407918,207295)),33,23),((367,(407918,207295)),34,24),((368,(407918,207295)),35,25),((369,(407918,207294)),36,26),((370,(407918,207294)),37,27),((371,(407918,207294)),38,28),((372,(407918,207294)),39,29),((373,(407918,207294)),40,30),((374,(407918,207294)),41,18),((375,(407918,207294)),42,19),((376,(407918,207294)),43,20),((377,(502309,112909)),44,34),((378,(502309,112908)),0,35),((379,(502309,112908)),0,36),((380,(502309,112908)),0,37),((381,(502309,112908)),0,38),((382,(502309,112908)),0,39),((383,(502309,112908)),0,40),((384,(502309,112908)),0,41),((385,(502309,112908)),0,42),((386,(502309,112908)),0,43),((387,(502309,112908)),0,31),((388,(502309,112908)),0,32),((389,(502309,112908)),0,33),((400,(615217,1)),0,44)]
private def o71q12x30 : List Note := [((351,(324539,410286)),5,3),((360,(324538,410286)),14,4),((361,(324538,410286)),15,1),((363,(324538,410286)),17,2),((364,(407918,326933)),18,8),((365,(407918,326933)),19,9),((366,(407918,326933)),20,10),((367,(407918,326933)),21,11),((368,(407918,326933)),22,12),((369,(407918,326933)),23,13),((370,(407918,326933)),24,14),((371,(407918,326933)),25,15),((372,(407918,326933)),26,16),((373,(407918,326933)),27,17),((374,(407918,326933)),28,5),((375,(407918,326933)),29,6),((376,(407918,326933)),30,7),((377,(502309,232552)),31,21),((378,(502309,232552)),32,22),((379,(502309,232551)),33,23),((380,(502309,232551)),34,24),((381,(502309,232551)),35,25),((382,(502309,232551)),36,26),((383,(502309,232551)),37,27),((384,(502309,232551)),38,28),((385,(502309,232551)),39,29),((386,(502309,232551)),40,30),((387,(502309,232551)),41,18),((388,(502309,232551)),42,19),((389,(502309,232551)),43,20),((390,(615218,119647)),0,34),((391,(615218,119647)),0,35),((392,(615218,119647)),0,36),((393,(615218,119647)),0,37),((394,(615218,119647)),0,38),((395,(615218,119647)),0,39),((396,(615218,119647)),0,40),((397,(615218,119647)),0,41),((398,(615218,119647)),0,42),((399,(615218,119647)),0,43),((400,(615217,119648)),44,31),((401,(615217,119647)),0,32),((402,(615217,119647)),0,33),((410,(734865,1)),0,44)]
private def o71q12x31 : List Note := [((367,(407918,68778)),8,0),((370,(407918,484882)),11,2),((371,(407918,484882)),12,3),((373,(407918,484882)),14,4),((374,(407918,484882)),15,1),((377,(502309,390518)),18,8),((378,(502309,390518)),19,9),((379,(502309,390518)),20,10),((380,(502309,390518)),21,11),((381,(502309,390518)),22,12),((382,(502309,390518)),23,13),((383,(502309,390518)),24,14),((384,(502309,390518)),25,15),((385,(502309,390518)),26,16),((386,(502309,390518)),27,17),((387,(502309,390517)),28,5),((388,(502309,390517)),29,6),((389,(502309,390517)),30,7),((390,(615218,277618)),31,21),((391,(615218,277618)),32,22),((392,(615218,277618)),33,23),((393,(615218,277618)),34,24),((394,(615218,277618)),35,25),((395,(615218,277618)),36,26),((396,(615218,277618)),37,27),((397,(615218,277618)),38,28),((398,(615218,277618)),39,29),((399,(615218,277618)),40,30),((400,(615217,277619)),41,18),((401,(615217,277619)),42,19),((402,(615217,277618)),43,20),((403,(734866,157975)),0,34),((404,(734866,157975)),0,35),((405,(734866,157975)),0,36),((406,(734866,157975)),0,37),((407,(734866,157975)),0,38),((408,(734866,157975)),0,39),((409,(734866,157975)),0,40),((410,(734865,157976)),44,41),((411,(734865,157975)),0,42),((412,(734865,157975)),0,43),((413,(734865,157975)),0,31),((414,(734865,157975)),0,32),((415,(734865,157975)),0,33),((420,(892841,1)),0,44)]
private def o71q12x32 : List Note := [((380,(502309,141017)),9,1),((383,(502309,557121)),12,2),((384,(502309,557121)),13,3),((386,(502309,557121)),15,4),((387,(502309,557121)),16,5),((390,(615218,444239)),19,6),((391,(615218,444239)),20,7),((392,(615218,444239)),21,8),((393,(615218,444239)),22,9),((394,(615218,444239)),23,10),((395,(615218,444239)),24,11),((396,(615218,444239)),25,12),((397,(615218,444239)),26,13),((398,(615218,444239)),27,14),((399,(615218,444239)),28,15),((400,(615217,444239)),29,16),((401,(615217,444239)),30,17),((402,(615217,444239)),31,18),((403,(734866,324600)),32,19),((404,(734866,324600)),33,20),((405,(734866,324600)),34,21),((406,(734866,324600)),35,22),((407,(734866,324600)),36,23),((408,(734866,324600)),37,24),((409,(734866,324600)),38,25),((410,(734865,324601)),39,26),((411,(734865,324601)),40,27),((412,(734865,324601)),41,28),((413,(734865,324601)),42,29),((414,(734865,324601)),43,30),((415,(734865,324600)),44,31),((416,(892842,166629)),0,32),((417,(892842,166629)),0,33),((418,(892842,166629)),0,34),((419,(892842,166629)),0,35),((420,(892841,166630)),45,36),((421,(892841,166630)),0,37),((422,(892841,166630)),0,38),((423,(892841,166630)),0,39),((424,(892841,166629)),0,40),((425,(892841,166629)),0,41),((426,(892841,166629)),0,42),((427,(892841,166629)),0,43),((428,(892841,166629)),0,44),((433,(1059471,1)),0,45)]
private def o71q12x33 : List Note := [((393,(615218,222843)),9,1),((396,(615218,638947)),12,2),((397,(615218,638947)),13,3),((399,(615218,638947)),15,4),((400,(615217,638948)),16,5),((403,(734866,519326)),19,6),((404,(734866,519326)),20,7),((405,(734866,519326)),21,8),((406,(734866,519326)),22,9),((407,(734866,519326)),23,10),((408,(734866,519326)),24,11),((409,(734866,519326)),25,12),((410,(734865,519327)),26,13),((411,(734865,519327)),27,14),((412,(734865,519327)),28,15),((413,(734865,519326)),29,16),((414,(734865,519326)),30,17),((415,(734865,519326)),31,18),((416,(892842,361359)),32,19),((417,(892842,361359)),33,20),((418,(892842,361359)),34,21),((419,(892842,361359)),35,22),((420,(892841,361360)),36,23),((421,(892841,361360)),37,24),((422,(892841,361360)),38,25),((423,(892841,361360)),39,26),((424,(892841,361360)),40,27),((425,(892841,361360)),41,28),((426,(892841,361360)),42,29),((427,(892841,361360)),43,30),((428,(892841,361359)),44,31),((429,(1059472,194734)),0,32),((430,(1059472,194734)),0,33),((431,(1059472,194734)),0,34),((432,(1059472,194734)),0,35),((433,(1059471,194735)),45,36),((434,(1059471,194735)),0,37),((435,(1059471,194735)),0,38),((436,(1059471,194735)),0,39),((437,(1059471,194734)),0,40),((438,(1059471,194734)),0,41),((439,(1059471,194734)),0,42),((440,(1059471,194734)),0,43),((441,(1059471,194734)),0,44),((446,(1254206,1)),0,45)]
private def o71q12x34 : List Note := [((403,(734866,329449)),6,1),((405,(734866,80596)),8,0),((406,(734866,745553)),9,2),((407,(734866,745553)),10,3),((409,(734866,745553)),12,4),((410,(734865,745554)),13,5),((416,(892842,587604)),19,9),((417,(892842,587604)),20,10),((418,(892842,587604)),21,11),((419,(892842,587604)),22,12),((420,(892841,587605)),23,13),((421,(892841,587605)),24,14),((422,(892841,587605)),25,15),((423,(892841,587604)),26,16),((424,(892841,587604)),27,17),((425,(892841,587604)),28,18),((426,(892841,587604)),29,6),((427,(892841,587604)),30,7),((428,(892841,587604)),31,8),((429,(1059472,420983)),32,22),((430,(1059472,420983)),33,23),((431,(1059472,420983)),34,24),((432,(1059472,420983)),35,25),((433,(1059471,420984)),36,26),((434,(1059471,420984)),37,27),((435,(1059471,420984)),38,28),((436,(1059471,420984)),39,29),((437,(1059471,420984)),40,30),((438,(1059471,420983)),41,31),((439,(1059471,420983)),42,19),((440,(1059471,420983)),43,20),((441,(1059471,420983)),44,21),((442,(1254207,226253)),0,35),((443,(1254207,226253)),0,36),((444,(1254207,226253)),0,37),((445,(1254207,226253)),0,38),((446,(1254206,226254)),45,39),((447,(1254206,226253)),0,40),((448,(1254206,226253)),0,41),((449,(1254206,226253)),0,42),((450,(1254206,226253)),0,43),((451,(1254206,226253)),0,44),((452,(1254206,226253)),0,32),((453,(1254206,226253)),0,33),((454,(1254206,226253)),0,34),((456,(1480460,1)),0,45)]
private def o71q12x35 : List Note := [((416,(892842,836871)),7,4),((418,(892842,836871)),9,5),((419,(892842,836871)),10,6),((425,(892841,420767)),16,1),((427,(892841,171914)),18,2),((428,(892841,836871)),19,3),((429,(1059472,670268)),20,11),((430,(1059472,670268)),21,12),((431,(1059472,670268)),22,13),((432,(1059472,670267)),23,14),((433,(1059471,670268)),24,15),((434,(1059471,670268)),25,16),((435,(1059471,670268)),26,17),((436,(1059471,670268)),27,18),((437,(1059471,670268)),28,19),((438,(1059471,670268)),29,7),((439,(1059471,670268)),30,8),((440,(1059471,670268)),31,9),((441,(1059471,670268)),32,10),((442,(1254207,475542)),33,24),((443,(1254207,475542)),34,25),((444,(1254207,475542)),35,26),((445,(1254207,475542)),36,27),((446,(1254206,475543)),37,28),((447,(1254206,475542)),38,29),((448,(1254206,475542)),39,30),((449,(1254206,475542)),40,31),((450,(1254206,475542)),41,32),((451,(1254206,475542)),42,20),((452,(1254206,475542)),43,21),((453,(1254206,475542)),44,22),((454,(1254206,475542)),45,23),((455,(1480461,249293)),0,37),((456,(1480460,249293)),46,38),((457,(1480460,249293)),0,39),((458,(1480460,249293)),0,40),((459,(1480460,249293)),0,41),((460,(1480460,249293)),0,42),((461,(1480460,249293)),0,43),((462,(1480460,249293)),0,44),((463,(1480460,249293)),0,45),((464,(1480460,249293)),0,33),((465,(1480460,249293)),0,34),((466,(1480460,249293)),0,35),((467,(1480460,249293)),0,36),((478,(1729753,1)),0,46)]
private def o71q12x36 : List Note := [((429,(1059472,957339)),7,3),((435,(1059471,541235)),13,4),((437,(1059471,292382)),15,5),((438,(1059471,957339)),16,6),((439,(1059471,957339)),17,1),((441,(1059471,957339)),19,2),((442,(1254207,762630)),20,10),((443,(1254207,762630)),21,11),((444,(1254207,762630)),22,12),((445,(1254207,762630)),23,13),((446,(1254206,762631)),24,14),((447,(1254206,762631)),25,15),((448,(1254206,762631)),26,16),((449,(1254206,762631)),27,17),((450,(1254206,762631)),28,18),((451,(1254206,762631)),29,19),((452,(1254206,762631)),30,7),((453,(1254206,762631)),31,8),((454,(1254206,762631)),32,9),((455,(1480461,536386)),33,23),((456,(1480460,536387)),34,24),((457,(1480460,536386)),35,25),((458,(1480460,536386)),36,26),((459,(1480460,536386)),37,27),((460,(1480460,536386)),38,28),((461,(1480460,536386)),39,29),((462,(1480460,536386)),40,30),((463,(1480460,536386)),41,31),((464,(1480460,536386)),42,32),((465,(1480460,536386)),43,20),((466,(1480460,536386)),44,21),((467,(1480460,536386)),45,22),((468,(1729754,287097)),0,36),((469,(1729754,287097)),0,37),((470,(1729754,287097)),0,38),((471,(1729754,287097)),0,39),((472,(1729754,287097)),0,40),((473,(1729754,287097)),0,41),((474,(1729754,287097)),0,42),((475,(1729754,287097)),0,43),((476,(1729754,287097)),0,44),((477,(1729754,287097)),0,45),((478,(1729753,287098)),46,33),((479,(1729753,287097)),0,34),((480,(1729753,287097)),0,35),((488,(2016851,1)),0,46)]
private def o71q12x37 : List Note := [((444,(1254207,675546)),9,2),((446,(1254206,426694)),11,3),((447,(1254206,1091651)),12,4),((448,(1254206,1091651)),13,5),((450,(1254206,1091651)),15,6),((451,(1254206,1091651)),16,1),((455,(1480461,865423)),20,11),((456,(1480460,865424)),21,12),((457,(1480460,865424)),22,13),((458,(1480460,865424)),23,14),((459,(1480460,865424)),24,15),((460,(1480460,865424)),25,16),((461,(1480460,865424)),26,17),((462,(1480460,865424)),27,18),((463,(1480460,865424)),28,19),((464,(1480460,865423)),29,7),((465,(1480460,865423)),30,8),((466,(1480460,865423)),31,9),((467,(1480460,865423)),32,10),((468,(1729754,616139)),33,24),((469,(1729754,616139)),34,25),((470,(1729754,616139)),35,26),((471,(1729754,616139)),36,27),((472,(1729754,616139)),37,28),((473,(1729754,616139)),38,29),((474,(1729754,616139)),39,30),((475,(1729754,616139)),40,31),((476,(1729754,616139)),41,32),((477,(1729754,616139)),42,20),((478,(1729753,616140)),43,21),((479,(1729753,616139)),44,22),((480,(1729753,616139)),45,23),((481,(2016852,329046)),0,37),((482,(2016852,329046)),0,38),((483,(2016852,329046)),0,39),((484,(2016852,329046)),0,40),((485,(2016852,329046)),0,41),((486,(2016852,329046)),0,42),((487,(2016852,329046)),0,43),((488,(2016851,329046)),46,44),((489,(2016851,329046)),0,45),((490,(2016851,329046)),0,33),((491,(2016851,329046)),0,34),((492,(2016851,329046)),0,35),((493,(2016851,329046)),0,36),((497,(2345898,1)),0,46)]
private def o71q12x38 : List Note := [((457,(1480460,793294)),9,1),((459,(1480460,544441)),11,2),((460,(1480460,1209398)),12,3),((461,(1480460,1209398)),13,4),((463,(1480460,1209398)),15,5),((464,(1480460,1209398)),16,6),((465,(1480460,34893)),17,0),((468,(1729754,960131)),20,7),((469,(1729754,960131)),21,8),((470,(1729754,960131)),22,9),((471,(1729754,960131)),23,10),((472,(1729754,960131)),24,11),((473,(1729754,960131)),25,12),((474,(1729754,960131)),26,13),((475,(1729754,960131)),27,14),((476,(1729754,960131)),28,15),((477,(1729754,960130)),29,16),((478,(1729753,960131)),30,17),((479,(1729753,960131)),31,18),((480,(1729753,960131)),32,19),((481,(2016852,673042)),33,20),((482,(2016852,673042)),34,21),((483,(2016852,673042)),35,22),((484,(2016852,673042)),36,23),((485,(2016852,673042)),37,24),((486,(2016852,673042)),38,25),((487,(2016852,673042)),39,26),((488,(2016851,673043)),40,27),((489,(2016851,673043)),41,28),((490,(2016851,673043)),42,29),((491,(2016851,673043)),43,30),((492,(2016851,673042)),44,31),((493,(2016851,673042)),45,32),((494,(2345899,344000)),0,33),((495,(2345899,344000)),0,34),((496,(2345899,344000)),0,35),((497,(2345898,344001)),46,36),((498,(2345898,344001)),0,37),((499,(2345898,344001)),0,38),((500,(2345898,344001)),0,39),((501,(2345898,344000)),0,40),((502,(2345898,344000)),0,41),((503,(2345898,344000)),0,42),((504,(2345898,344000)),0,43),((505,(2345898,344000)),0,44),((506,(2345898,344000)),0,45),((510,(2689899,1)),0,46)]
private def o71q12x39 : List Note := [((469,(1729754,721706)),9,2),((470,(1729754,1386663)),10,3),((471,(1729754,1386663)),11,4),((473,(1729754,1386663)),13,5),((474,(1729754,1386663)),14,6),((475,(1729754,212158)),15,7),((480,(1729753,970559)),20,1),((481,(2016852,1099592)),21,11),((482,(2016852,1099592)),22,12),((483,(2016852,1099592)),23,13),((484,(2016852,1099592)),24,14),((485,(2016852,1099592)),25,15),((486,(2016852,1099592)),26,16),((487,(2016852,1099591)),27,17),((488,(2016851,1099592)),28,18),((489,(2016851,1099592)),29,19),((490,(2016851,1099592)),30,20),((491,(2016851,1099592)),31,8),((492,(2016851,1099592)),32,9),((493,(2016851,1099592)),33,10),((494,(2345899,770554)),34,24),((495,(2345899,770554)),35,25),((496,(2345899,770554)),36,26),((497,(2345898,770555)),37,27),((498,(2345898,770555)),38,28),((499,(2345898,770555)),39,29),((500,(2345898,770555)),40,30),((501,(2345898,770555)),41,31),((502,(2345898,770554)),42,32),((503,(2345898,770554)),43,33),((504,(2345898,770554)),44,21),((505,(2345898,770554)),45,22),((506,(2345898,770554)),46,23),((507,(2689900,426558)),0,37),((508,(2689900,426558)),0,38),((509,(2689900,426558)),0,39),((510,(2689899,426559)),47,40),((511,(2689899,426558)),0,41),((512,(2689899,426558)),0,42),((513,(2689899,426558)),0,43),((514,(2689899,426558)),0,44),((515,(2689899,426558)),0,45),((516,(2689899,426558)),0,46),((517,(2689899,426558)),0,34),((518,(2689899,426558)),0,35),((519,(2689899,426558)),0,36),((520,(3116458,1)),0,47)]
private def o71q12x40 : List Note := [((482,(2016852,1544273)),9,4),((483,(2016852,1544273)),10,5),((484,(2016852,369768)),11,6),((489,(2016851,1128169)),16,7),((491,(2016851,879316)),18,1),((492,(2016851,1544273)),19,2),((493,(2016851,1544273)),20,3),((494,(2345899,1215253)),21,12),((495,(2345899,1215253)),22,13),((496,(2345899,1215252)),23,14),((497,(2345898,1215253)),24,15),((498,(2345898,1215253)),25,16),((499,(2345898,1215253)),26,17),((500,(2345898,1215253)),27,18),((501,(2345898,1215253)),28,19),((502,(2345898,1215253)),29,20),((503,(2345898,1215253)),30,8),((504,(2345898,1215253)),31,9),((505,(2345898,1215253)),32,10),((506,(2345898,1215253)),33,11),((507,(2689900,871261)),34,25),((508,(2689900,871261)),35,26),((509,(2689900,871261)),36,27),((510,(2689899,871262)),37,28),((511,(2689899,871261)),38,29),((512,(2689899,871261)),39,30),((513,(2689899,871261)),40,31),((514,(2689899,871261)),41,32),((515,(2689899,871261)),42,33),((516,(2689899,871261)),43,21),((517,(2689899,871261)),44,22),((518,(2689899,871261)),45,23),((519,(2689899,871261)),46,24),((520,(3116458,444707)),47,38),((521,(3116458,444707)),0,39),((522,(3116458,444707)),0,40),((523,(3116458,444707)),0,41),((524,(3116458,444707)),0,42),((525,(3116458,444707)),0,43),((526,(3116458,444707)),0,44),((527,(3116458,444707)),0,45),((528,(3116458,444707)),0,46),((529,(3116458,444707)),0,34),((530,(3116458,444707)),0,35),((531,(3116458,444707)),0,36),((532,(3116458,444707)),0,37),((542,(3561165,1)),0,47)]
private def o71q12x41 : List Note := [((498,(2345898,1281859)),12,4),((500,(2345898,1033006)),14,5),((501,(2345898,1697963)),15,6),((502,(2345898,1697963)),16,7),((503,(2345898,81028)),17,0),((504,(2345898,1697963)),18,1),((505,(2345898,1697963)),19,2),((506,(2345898,523458)),20,3),((507,(2689900,1353988)),21,12),((508,(2689900,1353988)),22,13),((509,(2689900,1353988)),23,14),((510,(2689899,1353989)),24,15),((511,(2689899,1353989)),25,16),((512,(2689899,1353989)),26,17),((513,(2689899,1353989)),27,18),((514,(2689899,1353989)),28,19),((515,(2689899,1353989)),29,20),((516,(2689899,1353989)),30,8),((517,(2689899,1353989)),31,9),((518,(2689899,1353988)),32,10),((519,(2689899,1353988)),33,11),((520,(3116458,927439)),34,25),((521,(3116458,927439)),35,26),((522,(3116458,927439)),36,27),((523,(3116458,927439)),37,28),((524,(3116458,927439)),38,29),((525,(3116458,927439)),39,30),((526,(3116458,927439)),40,31),((527,(3116458,927439)),41,32),((528,(3116458,927439)),42,33),((529,(3116458,927439)),43,21),((530,(3116458,927439)),44,22),((531,(3116458,927439)),45,23),((532,(3116458,927439)),46,24),((533,(3561166,482736)),0,38),((534,(3561166,482736)),0,39),((535,(3561166,482736)),0,40),((536,(3561166,482736)),0,41),((537,(3561166,482736)),0,42),((538,(3561166,482736)),0,43),((539,(3561166,482736)),0,44),((540,(3561166,482736)),0,45),((541,(3561166,482736)),0,46),((542,(3561165,482736)),47,34),((543,(3561165,482736)),0,35),((544,(3561165,482736)),0,36),((545,(3561165,482736)),0,37),((551,(4043902,1)),0,47)]
private def o71q12x42 : List Note := [((507,(2689900,91825)),9,0),((508,(2689900,1440498)),10,1),((509,(2689900,49697)),11,0),((510,(2689899,1191646)),12,2),((511,(2689899,1856603)),13,3),((512,(2689899,1856603)),14,4),((513,(2689899,239668)),15,5),((514,(2689899,1856603)),16,6),((515,(2689899,1856603)),17,7),((516,(2689899,682098)),18,8),((520,(3116458,1430071)),22,12),((521,(3116458,1430071)),23,13),((522,(3116458,1430071)),24,14),((523,(3116458,1430071)),25,15),((524,(3116458,1430071)),26,16),((525,(3116458,1430071)),27,17),((526,(3116458,1430071)),28,18),((527,(3116458,1430071)),29,19),((528,(3116458,1430070)),30,20),((529,(3116458,1430070)),31,21),((530,(3116458,1430070)),32,9),((531,(3116458,1430070)),33,10),((532,(3116458,1430070)),34,11),((533,(3561166,985372)),35,25),((534,(3561166,985372)),36,26),((535,(3561166,985372)),37,27),((536,(3561166,985372)),38,28),((537,(3561166,985372)),39,29),((538,(3561166,985372)),40,30),((539,(3561166,985372)),41,31),((540,(3561166,985372)),42,32),((541,(3561166,985372)),43,33),((542,(3561165,985373)),44,34),((543,(3561165,985372)),45,22),((544,(3561165,985372)),46,23),((545,(3561165,985372)),47,24),((546,(4043903,502640)),0,38),((547,(4043903,502640)),0,39),((548,(4043903,502640)),0,40),((549,(4043903,502640)),0,41),((550,(4043903,502640)),0,42),((551,(4043902,502641)),48,43),((552,(4043902,502640)),0,44),((553,(4043902,502640)),0,45),((554,(4043902,502640)),0,46),((555,(4043902,502640)),0,47),((556,(4043902,502640)),0,35),((557,(4043902,502640)),0,36),((558,(4043902,502640)),0,37),((561,(4546543,1)),0,48)]
private def o71q12x43 : List Note := [((520,(3116458,2065339)),11,5),((521,(3116458,2065339)),12,6),((522,(3116458,448404)),13,7),((523,(3116458,2065339)),14,8),((524,(3116458,2065339)),15,9),((525,(3116458,890834)),16,10),((529,(3116458,300561)),20,1),((530,(3116458,1649234)),21,2),((531,(3116458,258433)),22,3),((532,(3116458,1400381)),23,4),((533,(3561166,1620658)),24,15),((534,(3561166,1620658)),25,16),((535,(3561166,1620658)),26,17),((536,(3561166,1620658)),27,18),((537,(3561166,1620657)),28,19),((538,(3561166,1620657)),29,20),((539,(3561166,1620657)),30,21),((540,(3561166,1620657)),31,22),((541,(3561166,1620657)),32,23),((542,(3561165,1620658)),33,11),((543,(3561165,1620658)),34,12),((544,(3561165,1620658)),35,13),((545,(3561165,1620658)),36,14),((546,(4043903,1137930)),37,28),((547,(4043903,1137930)),38,29),((548,(4043903,1137930)),39,30),((549,(4043903,1137930)),40,31),((550,(4043903,1137930)),41,32),((551,(4043902,1137931)),42,33),((552,(4043902,1137930)),43,34),((553,(4043902,1137930)),44,35),((554,(4043902,1137930)),45,36),((555,(4043902,1137930)),46,24),((556,(4043902,1137930)),47,25),((557,(4043902,1137930)),48,26),((558,(4043902,1137930)),49,27),((559,(4546544,635294)),0,41),((560,(4546544,635294)),0,42),((561,(4546543,635294)),50,43),((562,(4546543,635294)),0,44),((563,(4546543,635294)),0,45),((564,(4546543,635294)),0,46),((565,(4546543,635294)),0,47),((566,(4546543,635294)),0,48),((567,(4546543,635294)),0,49),((568,(4546543,635294)),0,37),((569,(4546543,635294)),0,38),((570,(4546543,635294)),0,39),((571,(4546543,635294)),0,40),((583,(5181837,1)),0,50)]
private def o71q12x44 : List Note := [((533,(3561166,2413251)),11,5),((534,(3561166,1238746)),12,6),((538,(3561166,648473)),16,7),((539,(3561166,1997146)),17,8),((540,(3561166,606345)),18,9),((541,(3561166,1748293)),19,10),((542,(3561165,2413251)),20,1),((543,(3561165,2413251)),21,2),((544,(3561165,796316)),22,3),((545,(3561165,2413251)),23,4),((546,(4043903,1930540)),24,15),((547,(4043903,1930540)),25,16),((548,(4043903,1930540)),26,17),((549,(4043903,1930540)),27,18),((550,(4043903,1930540)),28,19),((551,(4043902,1930541)),29,20),((552,(4043902,1930541)),30,21),((553,(4043902,1930541)),31,22),((554,(4043902,1930541)),32,23),((555,(4043902,1930541)),33,11),((556,(4043902,1930541)),34,12),((557,(4043902,1930541)),35,13),((558,(4043902,1930541)),36,14),((559,(4546544,1427909)),37,28),((560,(4546544,1427909)),38,29),((561,(4546543,1427909)),39,30),((562,(4546543,1427909)),40,31),((563,(4546543,1427909)),41,32),((564,(4546543,1427909)),42,33),((565,(4546543,1427909)),43,34),((566,(4546543,1427909)),44,35),((567,(4546543,1427909)),45,36),((568,(4546543,1427909)),46,24),((569,(4546543,1427909)),47,25),((570,(4546543,1427909)),48,26),((571,(4546543,1427909)),49,27),((572,(5181838,792619)),0,41),((573,(5181838,792619)),0,42),((574,(5181838,792619)),0,43),((575,(5181838,792619)),0,44),((576,(5181838,792619)),0,45),((577,(5181838,792619)),0,46),((578,(5181838,792619)),0,47),((579,(5181838,792619)),0,48),((580,(5181838,792619)),0,49),((581,(5181838,792619)),0,37),((582,(5181838,792619)),0,38),((583,(5181837,792619)),50,39),((584,(5181837,792619)),0,40),((592,(5974457,1)),0,50)]
private def o71q12x45 : List Note := [((548,(4043903,1016774)),13,3),((549,(4043903,2365447)),14,4),((550,(4043903,974646)),15,5),((551,(4043902,2116595)),16,6),((552,(4043902,2781552)),17,7),((553,(4043902,2781552)),18,8),((554,(4043902,1164617)),19,9),((555,(4043902,2781552)),20,10),((556,(4043902,2781552)),21,1),((557,(4043902,1607047)),22,2),((559,(4546544,2278937)),24,14),((560,(4546544,2278937)),25,15),((561,(4546543,2278938)),26,16),((562,(4546543,2278938)),27,17),((563,(4546543,2278938)),28,18),((564,(4546543,2278938)),29,19),((565,(4546543,2278938)),30,20),((566,(4546543,2278938)),31,21),((567,(4546543,2278938)),32,22),((568,(4546543,2278938)),33,23),((569,(4546543,2278937)),34,11),((570,(4546543,2278937)),35,12),((571,(4546543,2278937)),36,13),((572,(5181838,1643652)),37,27),((573,(5181838,1643652)),38,28),((574,(5181838,1643652)),39,29),((575,(5181838,1643652)),40,30),((576,(5181838,1643652)),41,31),((577,(5181838,1643652)),42,32),((578,(5181838,1643652)),43,33),((579,(5181838,1643652)),44,34),((580,(5181838,1643652)),45,35),((581,(5181838,1643652)),46,36),((582,(5181838,1643652)),47,24),((583,(5181837,1643653)),48,25),((584,(5181837,1643652)),49,26),((585,(5974458,851037)),0,40),((586,(5974458,851037)),0,41),((587,(5974458,851037)),0,42),((588,(5974458,851037)),0,43),((589,(5974458,851037)),0,44),((590,(5974458,851037)),0,45),((591,(5974458,851037)),0,46),((592,(5974457,851038)),50,47),((593,(5974457,851037)),0,48),((594,(5974457,851037)),0,49),((595,(5974457,851037)),0,37),((596,(5974457,851037)),0,38),((597,(5974457,851037)),0,39),((602,(6825495,1)),0,50)]
private def o71q12x46 : List Note := [((559,(4546544,257773)),11,0),((561,(4546543,1395563)),13,1),((562,(4546543,2744236)),14,2),((563,(4546543,1353435)),15,3),((564,(4546543,2495383)),16,4),((565,(4546543,3160340)),17,5),((566,(4546543,3160340)),18,6),((567,(4546543,1543405)),19,7),((568,(4546543,3160340)),20,8),((569,(4546543,3160340)),21,9),((570,(4546543,1985835)),22,10),((572,(5181838,2525072)),24,11),((573,(5181838,2525072)),25,12),((574,(5181838,2525072)),26,13),((575,(5181838,2525072)),27,14),((576,(5181838,2525072)),28,15),((577,(5181838,2525072)),29,16),((578,(5181838,2525072)),30,17),((579,(5181838,2525072)),31,18),((580,(5181838,2525072)),32,19),((581,(5181838,2525072)),33,20),((582,(5181838,2525071)),34,21),((583,(5181837,2525072)),35,22),((584,(5181837,2525072)),36,23),((585,(5974458,1732461)),37,24),((586,(5974458,1732461)),38,25),((587,(5974458,1732461)),39,26),((588,(5974458,1732461)),40,27),((589,(5974458,1732461)),41,28),((590,(5974458,1732461)),42,29),((591,(5974458,1732461)),43,30),((592,(5974457,1732462)),44,31),((593,(5974457,1732462)),45,32),((594,(5974457,1732462)),46,33),((595,(5974457,1732462)),47,34),((596,(5974457,1732462)),48,35),((597,(5974457,1732461)),49,36),((598,(6825496,881428)),0,37),((599,(6825496,881428)),0,38),((600,(6825496,881428)),0,39),((601,(6825496,881428)),0,40),((602,(6825495,881429)),50,41),((603,(6825495,881429)),0,42),((604,(6825495,881429)),0,43),((605,(6825495,881429)),0,44),((606,(6825495,881428)),0,45),((607,(6825495,881428)),0,46),((608,(6825495,881428)),0,47),((609,(6825495,881428)),0,48),((610,(6825495,881428)),0,49),((615,(7706924,1)),0,50)]
private def o71q12x47 : List Note := [((572,(5181838,567125)),12,1),((574,(5181838,1704914)),14,2),((575,(5181838,3053587)),15,3),((576,(5181838,1662786)),16,4),((577,(5181838,2804734)),17,5),((578,(5181838,3469691)),18,6),((579,(5181838,3469691)),19,7),((580,(5181838,1852756)),20,8),((581,(5181838,3469691)),21,9),((582,(5181838,3469691)),22,10),((583,(5181837,2295187)),23,11),((585,(5974458,2677098)),25,12),((586,(5974458,2677098)),26,13),((587,(5974458,2677098)),27,14),((588,(5974458,2677098)),28,15),((589,(5974458,2677098)),29,16),((590,(5974458,2677098)),30,17),((591,(5974458,2677098)),31,18),((592,(5974457,2677099)),32,19),((593,(5974457,2677099)),33,20),((594,(5974457,2677099)),34,21),((595,(5974457,2677098)),35,22),((596,(5974457,2677098)),36,23),((597,(5974457,2677098)),37,24),((598,(6825496,1826069)),38,25),((599,(6825496,1826069)),39,26),((600,(6825496,1826069)),40,27),((601,(6825496,1826069)),41,28),((602,(6825495,1826070)),42,29),((603,(6825495,1826070)),43,30),((604,(6825495,1826070)),44,31),((605,(6825495,1826070)),45,32),((606,(6825495,1826070)),46,33),((607,(6825495,1826070)),47,34),((608,(6825495,1826070)),48,35),((609,(6825495,1826070)),49,36),((610,(6825495,1826069)),50,37),((611,(7706925,944645)),0,38),((612,(7706925,944645)),0,39),((613,(7706925,944645)),0,40),((614,(7706925,944645)),0,41),((615,(7706924,944646)),51,42),((616,(7706924,944646)),0,43),((617,(7706924,944646)),0,44),((618,(7706924,944646)),0,45),((619,(7706924,944645)),0,46),((620,(7706924,944645)),0,47),((621,(7706924,944645)),0,48),((622,(7706924,944645)),0,49),((623,(7706924,944645)),0,50),((628,(8651570,1)),0,51)]
private def o71q12x48 : List Note := [((585,(5974458,820277)),12,1),((587,(5974458,1958066)),14,2),((588,(5974458,3306739)),15,3),((589,(5974458,1915938)),16,4),((590,(5974458,3057886)),17,5),((591,(5974458,3722843)),18,6),((592,(5974457,3722844)),19,7),((593,(5974457,2105909)),20,8),((594,(5974457,3722844)),21,9),((595,(5974457,3722844)),22,10),((596,(5974457,2548339)),23,11),((598,(6825496,2871832)),25,12),((599,(6825496,2871832)),26,13),((600,(6825496,2871832)),27,14),((601,(6825496,2871832)),28,15),((602,(6825495,2871833)),29,16),((603,(6825495,2871833)),30,17),((604,(6825495,2871833)),31,18),((605,(6825495,2871833)),32,19),((606,(6825495,2871833)),33,20),((607,(6825495,2871833)),34,21),((608,(6825495,2871832)),35,22),((609,(6825495,2871832)),36,23),((610,(6825495,2871832)),37,24),((611,(7706925,1990412)),38,25),((612,(7706925,1990412)),39,26),((613,(7706925,1990412)),40,27),((614,(7706925,1990412)),41,28),((615,(7706924,1990413)),42,29),((616,(7706924,1990413)),43,30),((617,(7706924,1990413)),44,31),((618,(7706924,1990413)),45,32),((619,(7706924,1990413)),46,33),((620,(7706924,1990413)),47,34),((621,(7706924,1990413)),48,35),((622,(7706924,1990413)),49,36),((623,(7706924,1990412)),50,37),((624,(8651571,1045771)),0,38),((625,(8651571,1045771)),0,39),((626,(8651571,1045771)),0,40),((627,(8651571,1045771)),0,41),((628,(8651570,1045772)),51,42),((629,(8651570,1045772)),0,43),((630,(8651570,1045772)),0,44),((631,(8651570,1045772)),0,45),((632,(8651570,1045771)),0,46),((633,(8651570,1045771)),0,47),((634,(8651570,1045771)),0,48),((635,(8651570,1045771)),0,49),((636,(8651570,1045771)),0,50),((641,(9697342,1)),0,51)]
private def o71q12x49 : List Note := [((598,(6825496,3536920)),12,3),((599,(6825496,2146119)),13,4),((600,(6825496,3288067)),14,5),((601,(6825496,3953024)),15,6),((602,(6825495,3953025)),16,7),((603,(6825495,2336090)),17,8),((604,(6825495,3953025)),18,9),((605,(6825495,3953025)),19,10),((606,(6825495,2778520)),20,11),((608,(6825495,1050458)),22,1),((609,(6825495,140608)),23,0),((610,(6825495,2188247)),24,2),((611,(7706925,3071622)),25,15),((612,(7706925,3071622)),26,16),((613,(7706925,3071622)),27,17),((614,(7706925,3071622)),28,18),((615,(7706924,3071623)),29,19),((616,(7706924,3071623)),30,20),((617,(7706924,3071623)),31,21),((618,(7706924,3071622)),32,22),((619,(7706924,3071622)),33,23),((620,(7706924,3071622)),34,24),((621,(7706924,3071622)),35,12),((622,(7706924,3071622)),36,13),((623,(7706924,3071622)),37,14),((624,(8651571,2126985)),38,28),((625,(8651571,2126985)),39,29),((626,(8651571,2126985)),40,30),((627,(8651571,2126985)),41,31),((628,(8651570,2126986)),42,32),((629,(8651570,2126986)),43,33),((630,(8651570,2126986)),44,34),((631,(8651570,2126986)),45,35),((632,(8651570,2126986)),46,36),((633,(8651570,2126985)),47,37),((634,(8651570,2126985)),48,25),((635,(8651570,2126985)),49,26),((636,(8651570,2126985)),50,27),((637,(9697343,1081218)),0,41),((638,(9697343,1081218)),0,42),((639,(9697343,1081218)),0,43),((640,(9697343,1081218)),0,44),((641,(9697342,1081219)),51,45),((642,(9697342,1081218)),0,46),((643,(9697342,1081218)),0,47),((644,(9697342,1081218)),0,48),((645,(9697342,1081218)),0,49),((646,(9697342,1081218)),0,50),((647,(9697342,1081218)),0,38),((648,(9697342,1081218)),0,39),((649,(9697342,1081218)),0,40),((651,(10778561,1)),0,51)]
private def o71q12x50 : List Note := [((611,(7706925,4343751)),13,4),((612,(7706925,4343751)),14,5),((613,(7706925,2726816)),15,6),((614,(7706925,4343751)),16,7),((615,(7706924,4343752)),17,8),((616,(7706924,3169247)),18,9),((618,(7706924,1441185)),20,10),((619,(7706924,531335)),21,11),((620,(7706924,2578974)),22,12),((621,(7706924,3927647)),23,1),((622,(7706924,2536846)),24,2),((623,(7706924,3678794)),25,3),((624,(8651571,3399132)),26,16),((625,(8651571,3399132)),27,17),((626,(8651571,3399132)),28,18),((627,(8651571,3399132)),29,19),((628,(8651570,3399132)),30,20),((629,(8651570,3399132)),31,21),((630,(8651570,3399132)),32,22),((631,(8651570,3399132)),33,23),((632,(8651570,3399132)),34,24),((633,(8651570,3399132)),35,25),((634,(8651570,3399132)),36,13),((635,(8651570,3399132)),37,14),((636,(8651570,3399132)),38,15),((637,(9697343,2353369)),39,29),((638,(9697343,2353369)),40,30),((639,(9697343,2353369)),41,31),((640,(9697343,2353369)),42,32),((641,(9697342,2353370)),43,33),((642,(9697342,2353370)),44,34),((643,(9697342,2353369)),45,35),((644,(9697342,2353369)),46,36),((645,(9697342,2353369)),47,37),((646,(9697342,2353369)),48,38),((647,(9697342,2353369)),49,26),((648,(9697342,2353369)),50,27),((649,(9697342,2353369)),51,28),((650,(10778562,1272155)),0,42),((651,(10778561,1272156)),52,43),((652,(10778561,1272155)),0,44),((653,(10778561,1272155)),0,45),((654,(10778561,1272155)),0,46),((655,(10778561,1272155)),0,47),((656,(10778561,1272155)),0,48),((657,(10778561,1272155)),0,49),((658,(10778561,1272155)),0,50),((659,(10778561,1272155)),0,51),((660,(10778561,1272155)),0,39),((661,(10778561,1272155)),0,40),((662,(10778561,1272155)),0,41),((674,(12050716,1)),0,52)]
private def o71q12x51 : List Note := [((624,(8651571,4797333)),13,5),((625,(8651571,3622828)),14,6),((627,(8651571,1894766)),16,7),((628,(8651570,984917)),17,8),((629,(8651570,3032556)),18,9),((630,(8651570,4381229)),19,10),((631,(8651570,2990428)),20,11),((632,(8651570,4132376)),21,12),((633,(8651570,4797333)),22,1),((634,(8651570,4797333)),23,2),((635,(8651570,3180398)),24,3),((636,(8651570,4797333)),25,4),((637,(9697343,3751587)),26,17),((638,(9697343,3751587)),27,18),((639,(9697343,3751587)),28,19),((640,(9697343,3751587)),29,20),((641,(9697342,3751588)),30,21),((642,(9697342,3751588)),31,22),((643,(9697342,3751588)),32,23),((644,(9697342,3751588)),33,24),((645,(9697342,3751588)),34,25),((646,(9697342,3751588)),35,13),((647,(9697342,3751588)),36,14),((648,(9697342,3751588)),37,15),((649,(9697342,3751588)),38,16),((650,(10778562,2670378)),39,30),((651,(10778561,2670379)),40,31),((652,(10778561,2670378)),41,32),((653,(10778561,2670378)),42,33),((654,(10778561,2670378)),43,34),((655,(10778561,2670378)),44,35),((656,(10778561,2670378)),45,36),((657,(10778561,2670378)),46,37),((658,(10778561,2670378)),47,38),((659,(10778561,2670378)),48,26),((660,(10778561,2670378)),49,27),((661,(10778561,2670378)),50,28),((662,(10778561,2670378)),51,29),((663,(12050717,1398227)),0,43),((664,(12050717,1398227)),0,44),((665,(12050717,1398227)),0,45),((666,(12050717,1398227)),0,46),((667,(12050717,1398227)),0,47),((668,(12050717,1398227)),0,48),((669,(12050717,1398227)),0,49),((670,(12050717,1398227)),0,50),((671,(12050717,1398227)),0,51),((672,(12050717,1398227)),0,39),((673,(12050717,1398227)),0,40),((674,(12050716,1398227)),52,41),((675,(12050716,1398227)),0,42),((683,(13448944,1)),0,52)]
private def o71q12x52 : List Note := [((637,(9697343,1472590)),13,4),((638,(9697343,3520229)),14,5),((639,(9697343,4868902)),15,6),((640,(9697343,3478101)),16,7),((641,(9697342,4620050)),17,8),((642,(9697342,5285007)),18,9),((643,(9697342,5285007)),19,10),((644,(9697342,3668072)),20,11),((645,(9697342,5285007)),21,12),((646,(9697342,5285007)),22,1),((647,(9697342,4110502)),23,2),((649,(9697342,2382440)),25,3),((650,(10778562,4203814)),26,17),((651,(10778561,4203815)),27,18),((652,(10778561,4203815)),28,19),((653,(10778561,4203815)),29,20),((654,(10778561,4203815)),30,21),((655,(10778561,4203815)),31,22),((656,(10778561,4203815)),32,23),((657,(10778561,4203815)),33,24),((658,(10778561,4203815)),34,25),((659,(10778561,4203814)),35,13),((660,(10778561,4203814)),36,14),((661,(10778561,4203814)),37,15),((662,(10778561,4203814)),38,16),((663,(12050717,2931668)),39,30),((664,(12050717,2931668)),40,31),((665,(12050717,2931668)),41,32),((666,(12050717,2931668)),42,33),((667,(12050717,2931668)),43,34),((668,(12050717,2931668)),44,35),((669,(12050717,2931668)),45,36),((670,(12050717,2931668)),46,37),((671,(12050717,2931668)),47,38),((672,(12050717,2931668)),48,26),((673,(12050717,2931668)),49,27),((674,(12050716,2931668)),50,28),((675,(12050716,2931668)),51,29),((676,(13448945,1533445)),0,43),((677,(13448945,1533445)),0,44),((678,(13448945,1533445)),0,45),((679,(13448945,1533445)),0,46),((680,(13448945,1533445)),0,47),((681,(13448945,1533445)),0,48),((682,(13448945,1533445)),0,49),((683,(13448944,1533445)),52,50),((684,(13448944,1533445)),0,51),((685,(13448944,1533445)),0,39),((686,(13448944,1533445)),0,40),((687,(13448944,1533445)),0,41),((688,(13448944,1533445)),0,42),((692,(14982390,1)),0,52)]
private def o71q12x53 : List Note := [((643,(9697342,366636)),7,0),((650,(10778562,4075124)),13,4),((651,(10778561,5217073)),14,5),((652,(10778561,5882030)),15,6),((653,(10778561,5882030)),16,7),((654,(10778561,4265095)),17,8),((655,(10778561,5882030)),18,9),((656,(10778561,5882030)),19,10),((657,(10778561,4707525)),20,11),((658,(10778561,544228)),21,0),((659,(10778561,2979463)),22,12),((660,(10778561,2069613)),23,1),((661,(10778561,4117252)),24,2),((662,(10778561,5465925)),25,3),((663,(12050717,4609901)),26,16),((664,(12050717,4609901)),27,17),((665,(12050717,4609901)),28,18),((666,(12050717,4609901)),29,19),((667,(12050717,4609901)),30,20),((668,(12050717,4609901)),31,21),((669,(12050717,4609900)),32,22),((670,(12050717,4609900)),33,23),((671,(12050717,4609900)),34,24),((672,(12050717,4609900)),35,25),((673,(12050717,4609900)),36,13),((674,(12050716,4609901)),37,14),((675,(12050716,4609901)),38,15),((676,(13448945,3211682)),39,29),((677,(13448945,3211682)),40,30),((678,(13448945,3211682)),41,31),((679,(13448945,3211682)),42,32),((680,(13448945,3211682)),43,33),((681,(13448945,3211682)),44,34),((682,(13448945,3211682)),45,35),((683,(13448944,3211683)),46,36),((684,(13448944,3211682)),47,37),((685,(13448944,3211682)),48,38),((686,(13448944,3211682)),49,26),((687,(13448944,3211682)),50,27),((688,(13448944,3211682)),51,28),((689,(14982391,1678241)),0,42),((690,(14982391,1678241)),0,43),((691,(14982391,1678241)),0,44),((692,(14982390,1678242)),52,45),((693,(14982390,1678241)),0,46),((694,(14982390,1678241)),0,47),((695,(14982390,1678241)),0,48),((696,(14982390,1678241)),0,49),((697,(14982390,1678241)),0,50),((698,(14982390,1678241)),0,51),((699,(14982390,1678241)),0,39),((700,(14982390,1678241)),0,40),((701,(14982390,1678241)),0,41),((702,(16660632,1)),0,52)]
private def o71q12x54 : List Note := [((651,(10778561,332728)),3,0),((652,(10778561,1014129)),4,1),((663,(12050717,4721651)),15,6),((664,(12050717,6338586)),16,7),((665,(12050717,6338586)),17,8),((666,(12050717,5164081)),18,9),((667,(12050717,1000784)),19,10),((668,(12050717,3436019)),20,11),((669,(12050717,2526169)),21,12),((670,(12050717,4573808)),22,13),((671,(12050717,5922481)),23,14),((672,(12050717,4531680)),24,2),((673,(12050717,5673628)),25,3),((674,(12050716,6338586)),26,4),((675,(12050716,6338586)),27,5),((676,(13448945,4940385)),28,19),((677,(13448945,4940385)),29,20),((678,(13448945,4940384)),30,21),((679,(13448945,4940384)),31,22),((680,(13448945,4940384)),32,23),((681,(13448945,4940384)),33,24),((682,(13448945,4940384)),34,25),((683,(13448944,4940385)),35,26),((684,(13448944,4940385)),36,27),((685,(13448944,4940385)),37,15),((686,(13448944,4940385)),38,16),((687,(13448944,4940385)),39,17),((688,(13448944,4940385)),40,18),((689,(14982391,3406948)),41,32),((690,(14982391,3406948)),42,33),((691,(14982391,3406948)),43,34),((692,(14982390,3406949)),44,35),((693,(14982390,3406948)),45,36),((694,(14982390,3406948)),46,37),((695,(14982390,3406948)),47,38),((696,(14982390,3406948)),48,39),((697,(14982390,3406948)),49,40),((698,(14982390,3406948)),50,28),((699,(14982390,3406948)),51,29),((700,(14982390,3406948)),52,30),((701,(14982390,3406948)),53,31),((702,(16660632,1728711)),54,45),((703,(16660632,1728711)),0,46),((704,(16660632,1728711)),0,47),((705,(16660632,1728711)),0,48),((706,(16660632,1728711)),0,49),((707,(16660632,1728711)),0,50),((708,(16660632,1728711)),0,51),((709,(16660632,1728711)),0,52),((710,(16660632,1728711)),0,53),((711,(16660632,1728711)),0,41),((712,(16660632,1728711)),0,42),((713,(16660632,1728711)),0,43),((714,(16660632,1728711)),0,44),((724,(18389343,1)),0,54)]
private def o71q12x55 : List Note := [((674,(12050716,947540)),14,1),((675,(12050716,1628941)),15,2),((676,(13448945,5652821)),16,6),((677,(13448945,1489524)),17,7),((678,(13448945,3924759)),18,8),((679,(13448945,3014909)),19,9),((680,(13448945,5062548)),20,10),((681,(13448945,6411221)),21,11),((682,(13448945,5020420)),22,12),((683,(13448944,6162369)),23,13),((684,(13448944,6827326)),24,14),((685,(13448944,6827326)),25,15),((686,(13448944,5210391)),26,3),((687,(13448944,6827326)),27,4),((688,(13448944,6827326)),28,5),((689,(14982391,5293906)),29,19),((690,(14982391,5293906)),30,20),((691,(14982391,5293906)),31,21),((692,(14982390,5293907)),32,22),((693,(14982390,5293907)),33,23),((694,(14982390,5293907)),34,24),((695,(14982390,5293907)),35,25),((696,(14982390,5293907)),36,26),((697,(14982390,5293907)),37,27),((698,(14982390,5293907)),38,28),((699,(14982390,5293907)),39,16),((700,(14982390,5293907)),40,17),((701,(14982390,5293906)),41,18),((702,(16660632,3615675)),42,32),((703,(16660632,3615674)),43,33),((704,(16660632,3615674)),44,34),((705,(16660632,3615674)),45,35),((706,(16660632,3615674)),46,36),((707,(16660632,3615674)),47,37),((708,(16660632,3615674)),48,38),((709,(16660632,3615674)),49,39),((710,(16660632,3615674)),50,40),((711,(16660632,3615674)),51,41),((712,(16660632,3615674)),52,29),((713,(16660632,3615674)),53,30),((714,(16660632,3615674)),54,31),((715,(18389344,1886967)),0,45),((716,(18389344,1886967)),0,46),((717,(18389344,1886967)),0,47),((718,(18389344,1886967)),0,48),((719,(18389344,1886967)),0,49),((720,(18389344,1886967)),0,50),((721,(18389344,1886967)),0,51),((722,(18389344,1886967)),0,52),((723,(18389344,1886967)),0,53),((724,(18389343,1886968)),55,54),((725,(18389343,1886967)),0,42),((726,(18389343,1886967)),0,43),((727,(18389343,1886967)),0,44),((734,(20276311,1)),0,55)]
private def o71q12x56 : List Note := [((676,(13448945,312050)),3,0),((678,(13448945,599287)),5,0),((684,(13448944,447838)),11,0),((685,(13448944,122080)),12,0),((687,(13448944,1547658)),14,1),((688,(13448944,2229059)),15,2),((689,(14982391,6117721)),16,3),((690,(14982391,1954424)),17,4),((691,(14982391,4389659)),18,5),((692,(14982390,3479810)),19,6),((693,(14982390,5527449)),20,7),((694,(14982390,6876122)),21,8),((695,(14982390,5485321)),22,9),((696,(14982390,6627269)),23,10),((697,(14982390,7292226)),24,11),((698,(14982390,7292226)),25,12),((699,(14982390,5675291)),26,13),((700,(14982390,7292226)),27,14),((701,(14982390,7292226)),28,15),((702,(16660632,5614011)),29,16),((703,(16660632,5614011)),30,17),((704,(16660632,5614011)),31,18),((705,(16660632,5614011)),32,19),((706,(16660632,5614011)),33,20),((707,(16660632,5614011)),34,21),((708,(16660632,5614011)),35,22),((709,(16660632,5614011)),36,23),((710,(16660632,5614011)),37,24),((711,(16660632,5614011)),38,25),((712,(16660632,5614011)),39,26),((713,(16660632,5614011)),40,27),((714,(16660632,5614010)),41,28),((715,(18389344,3885309)),42,29),((716,(18389344,3885308)),43,30),((717,(18389344,3885308)),44,31),((718,(18389344,3885308)),45,32),((719,(18389344,3885308)),46,33),((720,(18389344,3885308)),47,34),((721,(18389344,3885308)),48,35),((722,(18389344,3885308)),49,36),((723,(18389344,3885308)),50,37),((724,(18389343,3885309)),51,38),((725,(18389343,3885309)),52,39),((726,(18389343,3885309)),53,40),((727,(18389343,3885309)),54,41),((728,(20276312,1998345)),0,42),((729,(20276312,1998345)),0,43),((730,(20276312,1998345)),0,44),((731,(20276312,1998345)),0,45),((732,(20276312,1998345)),0,46),((733,(20276312,1998345)),0,47),((734,(20276311,1998346)),55,48),((735,(20276311,1998346)),0,49),((736,(20276311,1998346)),0,50),((737,(20276311,1998346)),0,51),((738,(20276311,1998345)),0,52),((739,(20276311,1998345)),0,53),((740,(20276311,1998345)),0,54),((747,(22274657,1)),0,55)]
private def o71q12x57 : List Note := [((693,(14982390,970241)),11,3),((694,(14982390,644483)),12,4),((696,(14982390,2070061)),14,5),((697,(14982390,2751462)),15,6),((698,(14982390,834453)),16,1),((700,(14982390,1121690)),18,2),((701,(14982390,211840)),19,0),((702,(16660632,5905056)),20,11),((703,(16660632,7253729)),21,12),((704,(16660632,5862928)),22,13),((705,(16660632,7004876)),23,14),((706,(16660632,7669833)),24,15),((707,(16660632,7669833)),25,16),((708,(16660632,6052898)),26,17),((709,(16660632,7669833)),27,18),((710,(16660632,7669833)),28,19),((711,(16660632,6495328)),29,7),((712,(16660632,2332031)),30,8),((713,(16660632,4767266)),31,9),((714,(16660632,3857416)),32,10),((715,(18389344,5941148)),33,24),((716,(18389344,5941148)),34,25),((717,(18389344,5941148)),35,26),((718,(18389344,5941148)),36,27),((719,(18389344,5941148)),37,28),((720,(18389344,5941148)),38,29),((721,(18389344,5941148)),39,30),((722,(18389344,5941148)),40,31),((723,(18389344,5941147)),41,32),((724,(18389343,5941148)),42,20),((725,(18389343,5941148)),43,21),((726,(18389343,5941148)),44,22),((727,(18389343,5941148)),45,23),((728,(20276312,4054189)),46,37),((729,(20276312,4054189)),47,38),((730,(20276312,4054189)),48,39),((731,(20276312,4054189)),49,40),((732,(20276312,4054189)),50,41),((733,(20276312,4054189)),51,42),((734,(20276311,4054190)),52,43),((735,(20276311,4054190)),53,44),((736,(20276311,4054190)),54,45),((737,(20276311,4054190)),55,33),((738,(20276311,4054189)),56,34),((739,(20276311,4054189)),57,35),((740,(20276311,4054189)),58,36),((741,(22274658,2055848)),0,50),((742,(22274658,2055848)),0,51),((743,(22274658,2055848)),0,52),((744,(22274658,2055848)),0,53),((745,(22274658,2055848)),0,54),((746,(22274658,2055848)),0,55),((747,(22274657,2055848)),59,56),((748,(22274657,2055848)),0,57),((749,(22274657,2055848)),0,58),((750,(22274657,2055848)),0,46),((751,(22274657,2055848)),0,47),((752,(22274657,2055848)),0,48),((753,(22274657,2055848)),0,49),((756,(24330506,1)),0,59)]
private def o71q12x58 : List Note := [((703,(16660632,1654195)),9,1),((704,(16660632,1328437)),10,2),((706,(16660632,2754015)),12,3),((707,(16660632,3435416)),13,4),((708,(16660632,1518407)),14,5),((710,(16660632,1805644)),16,6),((711,(16660632,895794)),17,7),((715,(18389344,7638360)),21,11),((716,(18389344,8303317)),22,12),((717,(18389344,8303317)),23,13),((718,(18389344,6686382)),24,14),((719,(18389344,8303317)),25,15),((720,(18389344,8303317)),26,16),((721,(18389344,7128812)),27,17),((722,(18389344,2965515)),28,18),((723,(18389344,5400750)),29,19),((724,(18389343,4490901)),30,20),((725,(18389343,6538540)),31,8),((726,(18389343,7887213)),32,9),((727,(18389343,6496412)),33,10),((728,(20276312,6416376)),34,24),((729,(20276312,6416376)),35,25),((730,(20276312,6416376)),36,26),((731,(20276312,6416376)),37,27),((732,(20276312,6416376)),38,28),((733,(20276312,6416375)),39,29),((734,(20276311,6416376)),40,30),((735,(20276311,6416376)),41,31),((736,(20276311,6416376)),42,32),((737,(20276311,6416376)),43,33),((738,(20276311,6416376)),44,21),((739,(20276311,6416376)),45,22),((740,(20276311,6416376)),46,23),((741,(22274658,4418039)),47,37),((742,(22274658,4418039)),48,38),((743,(22274658,4418039)),49,39),((744,(22274658,4418039)),50,40),((745,(22274658,4418039)),51,41),((746,(22274658,4418039)),52,42),((747,(22274657,4418040)),53,43),((748,(22274657,4418039)),54,44),((749,(22274657,4418039)),55,45),((750,(22274657,4418039)),56,46),((751,(22274657,4418039)),57,34),((752,(22274657,4418039)),58,35),((753,(22274657,4418039)),59,36),((754,(24330507,2362195)),0,50),((755,(24330507,2362195)),0,51),((756,(24330506,2362196)),60,52),((757,(24330506,2362195)),0,53),((758,(24330506,2362195)),0,54),((759,(24330506,2362195)),0,55),((760,(24330506,2362195)),0,56),((761,(24330506,2362195)),0,57),((762,(24330506,2362195)),0,58),((763,(24330506,2362195)),0,59),((764,(24330506,2362195)),0,47),((765,(24330506,2362195)),0,48),((766,(24330506,2362195)),0,49),((779,(26692701,1)),0,60)]
private def o71q12x59 : List Note := [((715,(18389344,416726)),8,0),((716,(18389344,2772558)),9,1),((717,(18389344,2446800)),10,2),((719,(18389344,3872378)),12,3),((720,(18389344,4553779)),13,4),((721,(18389344,2636770)),14,5),((723,(18389344,2924007)),16,6),((724,(18389343,2014158)),17,7),((728,(20276312,8598467)),21,8),((729,(20276312,9263424)),22,9),((730,(20276312,9263424)),23,10),((731,(20276312,7646489)),24,11),((732,(20276312,9263424)),25,12),((733,(20276312,9263424)),26,13),((734,(20276311,8088920)),27,14),((735,(20276311,3925623)),28,15),((736,(20276311,6360858)),29,16),((737,(20276311,5451008)),30,17),((738,(20276311,7498647)),31,18),((739,(20276311,8847320)),32,19),((740,(20276311,7456519)),33,20),((741,(22274658,7265105)),34,21),((742,(22274658,7265105)),35,22),((743,(22274658,7265105)),36,23),((744,(22274658,7265105)),37,24),((745,(22274658,7265105)),38,25),((746,(22274658,7265104)),39,26),((747,(22274657,7265105)),40,27),((748,(22274657,7265105)),41,28),((749,(22274657,7265105)),42,29),((750,(22274657,7265105)),43,30),((751,(22274657,7265105)),44,31),((752,(22274657,7265105)),45,32),((753,(22274657,7265105)),46,33),((754,(24330507,5209265)),47,34),((755,(24330507,5209265)),48,35),((756,(24330506,5209266)),49,36),((757,(24330506,5209266)),50,37),((758,(24330506,5209266)),51,38),((759,(24330506,5209266)),52,39),((760,(24330506,5209266)),53,40),((761,(24330506,5209265)),54,41),((762,(24330506,5209265)),55,42),((763,(24330506,5209265)),56,43),((764,(24330506,5209265)),57,44),((765,(24330506,5209265)),58,45),((766,(24330506,5209265)),59,46),((767,(26692702,2847075)),0,47),((768,(26692702,2847075)),0,48),((769,(26692702,2847075)),0,49),((770,(26692702,2847074)),0,50),((771,(26692702,2847074)),0,51),((772,(26692702,2847074)),0,52),((773,(26692702,2847074)),0,53),((774,(26692702,2847074)),0,54),((775,(26692702,2847074)),0,55),((776,(26692702,2847074)),0,56),((777,(26692702,2847074)),0,57),((778,(26692702,2847074)),0,58),((779,(26692701,2847075)),60,59),((792,(29539776,1)),0,60)]
private def o71q12x60 : List Note := [((728,(20276312,1528140)),9,1),((729,(20276312,3883972)),10,2),((730,(20276312,3558214)),11,3),((731,(20276312,576162)),12,0),((732,(20276312,4983792)),13,4),((733,(20276312,5665193)),14,5),((734,(20276311,3748185)),15,6),((735,(20276311,1056203)),16,0),((736,(20276311,4035422)),17,7),((737,(20276311,3125572)),18,8),((738,(20276311,27318)),19,0),((741,(22274658,9598503)),22,9),((742,(22274658,10263460)),23,10),((743,(22274658,10263460)),24,11),((744,(22274658,8646525)),25,12),((745,(22274658,10263460)),26,13),((746,(22274658,10263460)),27,14),((747,(22274657,9088956)),28,15),((748,(22274657,4925659)),29,16),((749,(22274657,7360894)),30,17),((750,(22274657,6451044)),31,18),((751,(22274657,8498683)),32,19),((752,(22274657,9847356)),33,20),((753,(22274657,8456555)),34,21),((754,(24330507,8207638)),35,22),((755,(24330507,8207638)),36,23),((756,(24330506,8207639)),37,24),((757,(24330506,8207639)),38,25),((758,(24330506,8207639)),39,26),((759,(24330506,8207638)),40,27),((760,(24330506,8207638)),41,28),((761,(24330506,8207638)),42,29),((762,(24330506,8207638)),43,30),((763,(24330506,8207638)),44,31),((764,(24330506,8207638)),45,32),((765,(24330506,8207638)),46,33),((766,(24330506,8207638)),47,34),((767,(26692702,5845452)),48,35),((768,(26692702,5845452)),49,36),((769,(26692702,5845452)),50,37),((770,(26692702,5845452)),51,38),((771,(26692702,5845452)),52,39),((772,(26692702,5845452)),53,40),((773,(26692702,5845452)),54,41),((774,(26692702,5845451)),55,42),((775,(26692702,5845451)),56,43),((776,(26692702,5845451)),57,44),((777,(26692702,5845451)),58,45),((778,(26692702,5845451)),59,46),((779,(26692701,5845452)),60,47),((780,(29539777,2998382)),0,48),((781,(29539777,2998382)),0,49),((782,(29539777,2998382)),0,50),((783,(29539777,2998381)),0,51),((784,(29539777,2998381)),0,52),((785,(29539777,2998381)),0,53),((786,(29539777,2998381)),0,54),((787,(29539777,2998381)),0,55),((788,(29539777,2998381)),0,56),((789,(29539777,2998381)),0,57),((790,(29539777,2998381)),0,58),((791,(29539777,2998381)),0,59),((792,(29539776,2998382)),61,60),((805,(32538158,1)),0,61)]
private def o71q12x61 : List Note := [((741,(22274658,2606052)),12,1),((742,(22274658,4961884)),13,2),((743,(22274658,4636126)),14,3),((744,(22274658,1654074)),15,4),((745,(22274658,6061704)),16,5),((746,(22274658,6743105)),17,6),((747,(22274657,4826097)),18,7),((748,(22274657,2134115)),19,8),((749,(22274657,5113334)),20,9),((750,(22274657,4203484)),21,10),((751,(22274657,1105230)),22,11),((752,(22274657,579489)),23,0),((753,(22274657,558413)),24,0),((754,(24330507,10618912)),25,12),((755,(24330507,11283869)),26,13),((756,(24330506,11283870)),27,14),((757,(24330506,9666935)),28,15),((758,(24330506,11283870)),29,16),((759,(24330506,11283870)),30,17),((760,(24330506,10109365)),31,18),((761,(24330506,5946068)),32,19),((762,(24330506,8381303)),33,20),((763,(24330506,7471453)),34,21),((764,(24330506,9519092)),35,22),((765,(24330506,10867765)),36,23),((766,(24330506,9476964)),37,24),((767,(26692702,8921701)),38,25),((768,(26692702,8921701)),39,26),((769,(26692702,8921701)),40,27),((770,(26692702,8921701)),41,28),((771,(26692702,8921701)),42,29),((772,(26692702,8921700)),43,30),((773,(26692702,8921700)),44,31),((774,(26692702,8921700)),45,32),((775,(26692702,8921700)),46,33),((776,(26692702,8921700)),47,34),((777,(26692702,8921700)),48,35),((778,(26692702,8921700)),49,36),((779,(26692701,8921701)),50,37),((780,(29539777,6074635)),51,38),((781,(29539777,6074635)),52,39),((782,(29539777,6074635)),53,40),((783,(29539777,6074635)),54,41),((784,(29539777,6074635)),55,42),((785,(29539777,6074635)),56,43),((786,(29539777,6074635)),57,44),((787,(29539777,6074634)),58,45),((788,(29539777,6074634)),59,46),((789,(29539777,6074634)),60,47),((790,(29539777,6074634)),61,48),((791,(29539777,6074634)),62,49),((792,(29539776,6074635)),63,50),((793,(32538159,3076258)),0,51),((794,(32538159,3076258)),0,52),((795,(32538159,3076258)),0,53),((796,(32538159,3076257)),0,54),((797,(32538159,3076257)),0,55),((798,(32538159,3076257)),0,56),((799,(32538159,3076257)),0,57),((800,(32538159,3076257)),0,58),((801,(32538159,3076257)),0,59),((802,(32538159,3076257)),0,60),((803,(32538159,3076257)),0,61),((804,(32538159,3076257)),0,62),((805,(32538158,3076258)),64,63),((818,(35614416,1)),0,64)]
private def o71q12x62 : List Note := [((749,(22274657,1010768)),9,0),((750,(22274657,100918)),10,0),((754,(24330507,3786754)),14,1),((755,(24330507,6142586)),15,2),((756,(24330506,5816829)),16,3),((757,(24330506,2834777)),17,4),((758,(24330506,7242407)),18,5),((759,(24330506,7923808)),19,6),((760,(24330506,6006799)),20,7),((761,(24330506,3314817)),21,8),((762,(24330506,6294036)),22,9),((763,(24330506,5384186)),23,10),((764,(24330506,2285932)),24,11),((765,(24330506,1760191)),25,12),((766,(24330506,1739115)),26,13),((767,(26692702,11493268)),27,14),((768,(26692702,12158225)),28,15),((769,(26692702,12158225)),29,16),((770,(26692702,10541290)),30,17),((771,(26692702,12158225)),31,18),((772,(26692702,12158225)),32,19),((773,(26692702,10983720)),33,20),((774,(26692702,6820423)),34,21),((775,(26692702,9255658)),35,22),((776,(26692702,8345808)),36,23),((777,(26692702,10393447)),37,24),((778,(26692702,11742120)),38,25),((779,(26692701,10351320)),39,26),((780,(29539777,9311177)),40,27),((781,(29539777,9311177)),41,28),((782,(29539777,9311177)),42,29),((783,(29539777,9311177)),43,30),((784,(29539777,9311177)),44,31),((785,(29539777,9311176)),45,32),((786,(29539777,9311176)),46,33),((787,(29539777,9311176)),47,34),((788,(29539777,9311176)),48,35),((789,(29539777,9311176)),49,36),((790,(29539777,9311176)),50,37),((791,(29539777,9311176)),51,38),((792,(29539776,9311177)),52,39),((793,(32538159,6312804)),53,40),((794,(32538159,6312804)),54,41),((795,(32538159,6312804)),55,42),((796,(32538159,6312804)),56,43),((797,(32538159,6312804)),57,44),((798,(32538159,6312804)),58,45),((799,(32538159,6312804)),59,46),((800,(32538159,6312803)),60,47),((801,(32538159,6312803)),61,48),((802,(32538159,6312803)),62,49),((803,(32538159,6312803)),63,50),((804,(32538159,6312803)),64,51),((805,(32538158,6312804)),65,52),((806,(35614417,3236551)),0,53),((807,(35614417,3236551)),0,54),((808,(35614417,3236551)),0,55),((809,(35614417,3236550)),0,56),((810,(35614417,3236550)),0,57),((811,(35614417,3236550)),0,58),((812,(35614417,3236550)),0,59),((813,(35614417,3236550)),0,60),((814,(35614417,3236550)),0,61),((815,(35614417,3236550)),0,62),((816,(35614417,3236550)),0,63),((817,(35614417,3236550)),0,64),((818,(35614416,3236551)),66,65),((831,(38850967,1)),0,66)]
private def o71q12x63 : List Note := [((755,(24330507,1021009)),4,0),((756,(24330506,1702411)),5,0),((759,(24330506,2802231)),8,1),((760,(24330506,1892381)),9,2),((763,(24330506,262609)),12,0),((767,(26692702,4319893)),16,6),((768,(26692702,8727523)),17,7),((769,(26692702,9408924)),18,8),((770,(26692702,7491915)),19,9),((771,(26692702,4799933)),20,10),((772,(26692702,7779152)),21,11),((773,(26692702,6869302)),22,12),((774,(26692702,3771048)),23,13),((775,(26692702,3245307)),24,14),((776,(26692702,3224231)),25,15),((777,(26692702,5271870)),26,3),((778,(26692702,7627702)),27,4),((779,(26692701,7301945)),28,5),((780,(29539777,11541527)),29,19),((781,(29539777,13158462)),30,20),((782,(29539777,13158462)),31,21),((783,(29539777,11983957)),32,22),((784,(29539777,7820660)),33,23),((785,(29539777,10255895)),34,24),((786,(29539777,9346045)),35,25),((787,(29539777,11393684)),36,26),((788,(29539777,12742357)),37,27),((789,(29539777,11351556)),38,28),((790,(29539777,12493504)),39,16),((791,(29539777,13158461)),40,17),((792,(29539776,13158462)),41,18),((793,(32538159,10160107)),42,32),((794,(32538159,10160107)),43,33),((795,(32538159,10160106)),44,34),((796,(32538159,10160106)),45,35),((797,(32538159,10160106)),46,36),((798,(32538159,10160106)),47,37),((799,(32538159,10160106)),48,38),((800,(32538159,10160106)),49,39),((801,(32538159,10160106)),50,40),((802,(32538159,10160106)),51,41),((803,(32538159,10160106)),52,29),((804,(32538159,10160106)),53,30),((805,(32538158,10160107)),54,31),((806,(35614417,7083858)),55,45),((807,(35614417,7083858)),56,46),((808,(35614417,7083858)),57,47),((809,(35614417,7083858)),58,48),((810,(35614417,7083857)),59,49),((811,(35614417,7083857)),60,50),((812,(35614417,7083857)),61,51),((813,(35614417,7083857)),62,52),((814,(35614417,7083857)),63,53),((815,(35614417,7083857)),64,54),((816,(35614417,7083857)),65,42),((817,(35614417,7083857)),66,43),((818,(35614416,7083858)),67,44),((819,(38850968,3847311)),0,58),((820,(38850968,3847311)),0,59),((821,(38850968,3847311)),0,60),((822,(38850968,3847311)),0,61),((823,(38850968,3847311)),0,62),((824,(38850968,3847311)),0,63),((825,(38850968,3847311)),0,64),((826,(38850968,3847311)),0,65),((827,(38850968,3847311)),0,66),((828,(38850968,3847311)),0,67),((829,(38850968,3847311)),0,55),((830,(38850968,3847311)),0,56),((831,(38850967,3847312)),68,57),((841,(42698279,1)),0,68)]
private def o71q12x64 : List Note := [((768,(26692702,2792762)),7,1),((769,(26692702,3474163)),8,2),((770,(26692702,1557154)),9,0),((771,(26692702,1594764)),10,0),((772,(26692702,4573983)),11,3),((773,(26692702,3664133)),12,4),((774,(26692702,565879)),13,0),((775,(26692702,646393)),14,0),((776,(26692702,2034361)),15,5),((780,(29539777,5606766)),19,6),((781,(29539777,10014396)),20,7),((782,(29539777,10695797)),21,8),((783,(29539777,8778788)),22,9),((784,(29539777,6086806)),23,10),((785,(29539777,9066025)),24,11),((786,(29539777,8156175)),25,12),((787,(29539777,5057921)),26,13),((788,(29539777,4532180)),27,14),((789,(29539777,4511104)),28,15),((790,(29539777,6558743)),29,16),((791,(29539777,8914575)),30,17),((792,(29539776,8588818)),31,18),((793,(32538159,12677093)),32,19),((794,(32538159,14294028)),33,20),((795,(32538159,14294028)),34,21),((796,(32538159,13119523)),35,22),((797,(32538159,8956226)),36,23),((798,(32538159,11391461)),37,24),((799,(32538159,10481611)),38,25),((800,(32538159,12529250)),39,26),((801,(32538159,13877923)),40,27),((802,(32538159,12487122)),41,28),((803,(32538159,13629070)),42,29),((804,(32538159,14294027)),43,30),((805,(32538158,14294028)),44,31),((806,(35614417,11217797)),45,32),((807,(35614417,11217797)),46,33),((808,(35614417,11217796)),47,34),((809,(35614417,11217796)),48,35),((810,(35614417,11217796)),49,36),((811,(35614417,11217796)),50,37),((812,(35614417,11217796)),51,38),((813,(35614417,11217796)),52,39),((814,(35614417,11217796)),53,40),((815,(35614417,11217796)),54,41),((816,(35614417,11217796)),55,42),((817,(35614417,11217796)),56,43),((818,(35614416,11217797)),57,44),((819,(38850968,7981255)),58,45),((820,(38850968,7981255)),59,46),((821,(38850968,7981255)),60,47),((822,(38850968,7981255)),61,48),((823,(38850968,7981254)),62,49),((824,(38850968,7981254)),63,50),((825,(38850968,7981254)),64,51),((826,(38850968,7981254)),65,52),((827,(38850968,7981254)),66,53),((828,(38850968,7981254)),67,54),((829,(38850968,7981254)),68,55),((830,(38850968,7981254)),69,56),((831,(38850967,7981255)),70,57),((832,(42698280,4133947)),0,58),((833,(42698280,4133947)),0,59),((834,(42698280,4133947)),0,60),((835,(42698280,4133947)),0,61),((836,(42698280,4133947)),0,62),((837,(42698280,4133947)),0,63),((838,(42698280,4133947)),0,64),((839,(42698280,4133947)),0,65),((840,(42698280,4133947)),0,66),((841,(42698279,4133948)),71,67),((842,(42698279,4133948)),0,68),((843,(42698279,4133948)),0,69),((844,(42698279,4133948)),0,70),((854,(46832227,1)),0,71)]
private def o71q12x65 : List Note := [((780,(29539777,3356979)),10,3),((781,(29539777,3394589)),11,4),((782,(29539777,6373808)),12,5),((783,(29539777,5463958)),13,6),((784,(29539777,2365704)),14,7),((785,(29539777,2446218)),15,8),((786,(29539777,3834186)),16,9),((787,(29539777,1743091)),17,0),((788,(29539777,1217350)),18,0),((789,(29539777,891592)),19,0),((791,(29539777,4592586)),21,1),((792,(29539776,5273988)),22,2),((793,(32538159,10427306)),23,13),((794,(32538159,7735324)),24,14),((795,(32538159,10714543)),25,15),((796,(32538159,9804693)),26,16),((797,(32538159,6706439)),27,17),((798,(32538159,6180698)),28,18),((799,(32538159,6159622)),29,19),((800,(32538159,8207261)),30,20),((801,(32538159,10563093)),31,21),((802,(32538159,10237335)),32,22),((803,(32538159,7255283)),33,10),((804,(32538159,11662913)),34,11),((805,(32538158,12344315)),35,12),((806,(35614417,14690165)),36,26),((807,(35614417,10526868)),37,27),((808,(35614417,12962103)),38,28),((809,(35614417,12052253)),39,29),((810,(35614417,14099892)),40,30),((811,(35614417,15448565)),41,31),((812,(35614417,14057764)),42,32),((813,(35614417,15199712)),43,33),((814,(35614417,15864669)),44,34),((815,(35614417,15864669)),45,35),((816,(35614417,14247734)),46,23),((817,(35614417,15864669)),47,24),((818,(35614416,15864670)),48,25),((819,(38850968,12628145)),49,39),((820,(38850968,12628145)),50,40),((821,(38850968,12628145)),51,41),((822,(38850968,12628145)),52,42),((823,(38850968,12628145)),53,43),((824,(38850968,12628145)),54,44),((825,(38850968,12628145)),55,45),((826,(38850968,12628145)),56,46),((827,(38850968,12628145)),57,47),((828,(38850968,12628145)),58,48),((829,(38850968,12628145)),59,36),((830,(38850968,12628145)),60,37),((831,(38850967,12628145)),61,38),((832,(42698280,8780843)),62,52),((833,(42698280,8780842)),63,53),((834,(42698280,8780842)),64,54),((835,(42698280,8780842)),65,55),((836,(42698280,8780842)),66,56),((837,(42698280,8780842)),67,57),((838,(42698280,8780842)),68,58),((839,(42698280,8780842)),69,59),((840,(42698280,8780842)),70,60),((841,(42698279,8780843)),71,61),((842,(42698279,8780843)),72,49),((843,(42698279,8780843)),73,50),((844,(42698279,8780843)),74,51),((845,(46832228,4646899)),0,65),((846,(46832228,4646899)),0,66),((847,(46832228,4646899)),0,67),((848,(46832228,4646899)),0,68),((849,(46832228,4646899)),0,69),((850,(46832228,4646899)),0,70),((851,(46832228,4646899)),0,71),((852,(46832228,4646899)),0,72),((853,(46832228,4646899)),0,73),((854,(46832227,4646900)),75,74),((855,(46832227,4646899)),0,62),((856,(46832227,4646899)),0,63),((857,(46832227,4646899)),0,64),((864,(51479127,1)),0,75)]
private def o71q12x66 : List Note := [((782,(29539777,1250032)),3,0),((791,(29539777,1060061)),11,0),((792,(29539776,150212)),12,0),((793,(32538159,4122285)),13,5),((794,(32538159,4202799)),14,6),((795,(32538159,5590767)),15,7),((796,(32538159,3499672)),16,8),((797,(32538159,2973931)),17,9),((798,(32538159,2648173)),18,10),((799,(32538159,1695517)),19,0),((800,(32538159,6349167)),20,11),((801,(32538159,7030568)),21,12),((802,(32538159,5113559)),22,1),((803,(32538159,5151169)),23,2),((804,(32538159,8130388)),24,3),((805,(32538158,7220539)),25,4),((806,(35614417,8385144)),26,17),((807,(35614417,7859403)),27,18),((808,(35614417,7838327)),28,19),((809,(35614417,9885966)),29,20),((810,(35614417,12241798)),30,21),((811,(35614417,11916040)),31,22),((812,(35614417,8933988)),32,23),((813,(35614417,13341618)),33,24),((814,(35614417,14023019)),34,25),((815,(35614417,12106010)),35,13),((816,(35614417,9414028)),36,14),((817,(35614417,12393247)),37,15),((818,(35614416,11483398)),38,16),((819,(38850968,15618304)),39,30),((820,(38850968,16966977)),40,31),((821,(38850968,15576176)),41,32),((822,(38850968,16718124)),42,33),((823,(38850968,17383081)),43,34),((824,(38850968,17383081)),44,35),((825,(38850968,15766146)),45,36),((826,(38850968,17383081)),46,37),((827,(38850968,17383081)),47,38),((828,(38850968,16208576)),48,26),((829,(38850968,12045279)),49,27),((830,(38850968,14480514)),50,28),((831,(38850967,13570665)),51,29),((832,(42698280,13535796)),52,43),((833,(42698280,13535796)),53,44),((834,(42698280,13535796)),54,45),((835,(42698280,13535796)),55,46),((836,(42698280,13535796)),56,47),((837,(42698280,13535796)),57,48),((838,(42698280,13535796)),58,49),((839,(42698280,13535796)),59,50),((840,(42698280,13535795)),60,51),((841,(42698279,13535796)),61,39),((842,(42698279,13535796)),62,40),((843,(42698279,13535796)),63,41),((844,(42698279,13535796)),64,42),((845,(46832228,9401857)),65,56),((846,(46832228,9401857)),66,57),((847,(46832228,9401857)),67,58),((848,(46832228,9401857)),68,59),((849,(46832228,9401857)),69,60),((850,(46832228,9401857)),70,61),((851,(46832228,9401857)),71,62),((852,(46832228,9401857)),72,63),((853,(46832228,9401857)),73,64),((854,(46832227,9401858)),74,52),((855,(46832227,9401857)),75,53),((856,(46832227,9401857)),76,54),((857,(46832227,9401857)),77,55),((858,(51479128,4754962)),0,69),((859,(51479128,4754962)),0,70),((860,(51479128,4754962)),0,71),((861,(51479128,4754962)),0,72),((862,(51479128,4754962)),0,73),((863,(51479128,4754962)),0,74),((864,(51479127,4754962)),78,75),((865,(51479127,4754962)),0,76),((866,(51479127,4754962)),0,77),((867,(51479127,4754962)),0,65),((868,(51479127,4754962)),0,66),((869,(51479127,4754962)),0,67),((870,(51479127,4754962)),0,68),((873,(56234090,1)),0,78)]
private def o71q12x67 : List Note := [((799,(32538159,59192)),10,0),((800,(32538159,3038411)),11,2),((801,(32538159,2128561)),12,3),((803,(32538159,1840413)),14,0),((804,(32538159,3228381)),15,1),((805,(32538158,1137287)),16,0),((806,(35614417,4874405)),17,8),((807,(35614417,4548647)),18,9),((808,(35614417,3595991)),19,10),((809,(35614417,8249641)),20,11),((810,(35614417,8931042)),21,12),((811,(35614417,7014033)),22,13),((812,(35614417,7051643)),23,14),((813,(35614417,10030862)),24,15),((814,(35614417,9121012)),25,16),((815,(35614417,6022758)),26,4),((816,(35614417,6103272)),27,5),((817,(35614417,7491240)),28,6),((818,(35614416,5400146)),29,7),((819,(38850968,13981979)),30,21),((820,(38850968,13656221)),31,22),((821,(38850968,10674169)),32,23),((822,(38850968,15081799)),33,24),((823,(38850968,15763200)),34,25),((824,(38850968,13846191)),35,26),((825,(38850968,11154209)),36,27),((826,(38850968,14133428)),37,28),((827,(38850968,13223578)),38,29),((828,(38850968,10125324)),39,17),((829,(38850968,9599583)),40,18),((830,(38850968,9578507)),41,19),((831,(38850967,11626147)),42,20),((832,(42698280,18512501)),43,34),((833,(42698280,18512501)),44,35),((834,(42698280,16895566)),45,36),((835,(42698280,18512501)),46,37),((836,(42698280,18512501)),47,38),((837,(42698280,17337996)),48,39),((838,(42698280,13174699)),49,40),((839,(42698280,15609934)),50,41),((840,(42698280,14700084)),51,42),((841,(42698279,16747724)),52,30),((842,(42698279,18096397)),53,31),((843,(42698279,16705596)),54,32),((844,(42698279,17847544)),55,33),((845,(46832228,14378580)),56,47),((846,(46832228,14378580)),57,48),((847,(46832228,14378580)),58,49),((848,(46832228,14378580)),59,50),((849,(46832228,14378579)),60,51),((850,(46832228,14378579)),61,52),((851,(46832228,14378579)),62,53),((852,(46832228,14378579)),63,54),((853,(46832228,14378579)),64,55),((854,(46832227,14378580)),65,43),((855,(46832227,14378580)),66,44),((856,(46832227,14378580)),67,45),((857,(46832227,14378580)),68,46),((858,(51479128,9731689)),69,60),((859,(51479128,9731689)),70,61),((860,(51479128,9731689)),71,62),((861,(51479128,9731689)),72,63),((862,(51479128,9731689)),73,64),((863,(51479128,9731689)),74,65),((864,(51479127,9731689)),75,66),((865,(51479127,9731689)),76,67),((866,(51479127,9731689)),77,68),((867,(51479127,9731689)),78,56),((868,(51479127,9731689)),79,57),((869,(51479127,9731689)),80,58),((870,(51479127,9731689)),81,59),((871,(56234091,4976731)),0,73),((873,(56234090,4976731)),82,75),((874,(56234090,4976731)),0,76),((875,(56234090,4976731)),0,77),((876,(56234090,4976731)),0,78),((877,(56234090,4976731)),0,79),((878,(56234090,4976731)),0,80),((879,(56234090,4976731)),0,81),((880,(56234090,4976731)),0,69),((881,(56234090,4976731)),0,70),((882,(56234090,4976731)),0,71),((883,(56234090,4976731)),0,72)]
private def o71q12x68 : List Note := [((807,(35614417,1548352)),8,0),((808,(35614417,1755075)),9,0),((809,(35614417,1229334)),10,0),((810,(35614417,1910735)),11,0),((812,(35614417,2306752)),13,1),((813,(35614417,5285971)),14,2),((814,(35614417,4376121)),15,3),((815,(35614417,1277867)),16,0),((816,(35614417,4087973)),17,4),((817,(35614417,5475941)),18,5),((818,(35614416,3384847)),19,6),((819,(38850968,6961672)),20,7),((820,(38850968,6635914)),21,8),((821,(38850968,5683258)),22,9),((822,(38850968,10336908)),23,10),((823,(38850968,11018309)),24,11),((824,(38850968,9101300)),25,12),((825,(38850968,9138910)),26,13),((826,(38850968,12118129)),27,14),((827,(38850968,11208279)),28,15),((828,(38850968,8110025)),29,16),((829,(38850968,8190539)),30,17),((830,(38850968,9578507)),31,18),((831,(38850967,7487413)),32,19),((832,(42698280,15458485)),33,20),((833,(42698280,15132727)),34,21),((834,(42698280,12150675)),35,22),((835,(42698280,16558305)),36,23),((836,(42698280,17239706)),37,24),((837,(42698280,15322697)),38,25),((838,(42698280,12630715)),39,26),((839,(42698280,15609934)),40,27),((840,(42698280,14700084)),41,28),((841,(42698279,11601831)),42,29),((842,(42698279,11076090)),43,30),((843,(42698279,9685289)),44,31),((844,(42698279,13102653)),45,32),((845,(46832228,19702371)),46,33),((846,(46832228,19702371)),47,34),((847,(46832228,18085436)),48,35),((848,(46832228,19702371)),49,36),((849,(46832228,19702371)),50,37),((850,(46832228,18527866)),51,38),((851,(46832228,14364569)),52,39),((852,(46832228,13838828)),53,40),((853,(46832228,14783168)),54,41),((854,(46832227,17937594)),55,42),((855,(46832227,19286267)),56,43),((856,(46832227,17895466)),57,44),((857,(46832227,19037414)),58,45),((858,(51479128,15055498)),59,46),((859,(51479128,15055498)),60,47),((860,(51479128,15055498)),61,48),((861,(51479128,15055498)),62,49),((862,(51479128,15055497)),63,50),((863,(51479128,15055497)),64,51),((864,(51479127,15055498)),65,52),((865,(51479127,15055498)),66,53),((866,(51479127,15055498)),67,54),((867,(51479127,15055498)),68,55),((868,(51479127,15055498)),69,56),((869,(51479127,15055498)),70,57),((870,(51479127,15055498)),71,58),((871,(56234091,10300544)),72,59),((873,(56234090,10300545)),73,61),((874,(56234090,10300545)),74,62),((875,(56234090,10300545)),75,63),((876,(56234090,10300545)),76,64),((877,(56234090,10300544)),77,65),((878,(56234090,10300544)),78,66),((879,(56234090,10300544)),79,67),((880,(56234090,10300544)),80,68),((881,(56234090,10300544)),81,69),((882,(56234090,10300544)),82,70),((883,(56234090,10300544)),83,71),((884,(61210822,5323818)),0,72),((886,(61210822,5323817)),0,73),((887,(61210822,5323817)),0,74),((888,(61210822,5323817)),0,75),((889,(61210822,5323817)),0,76),((890,(61210822,5323817)),0,77),((891,(61210822,5323817)),0,78),((892,(61210822,5323817)),0,79),((893,(61210822,5323817)),0,80),((896,(61210821,5323818)),0,83)]
private def o71q12x69 : List Note := [((813,(35614417,1221696)),6,0),((816,(35614417,23698)),9,0),((817,(35614417,230421)),10,0),((819,(38850968,4488648)),12,4),((820,(38850968,2571639)),13,0),((821,(38850968,4884665)),14,5),((822,(38850968,7863884)),15,6),((823,(38850968,6954034)),16,7),((824,(38850968,3855780)),17,8),((825,(38850968,6665886)),18,9),((826,(38850968,8053854)),19,10),((827,(38850968,5962759)),20,11),((828,(38850968,2020199)),21,0),((829,(38850968,4126264)),22,1),((830,(38850968,4332987)),23,2),((831,(38850967,3807247)),24,3),((832,(42698280,12985461)),25,16),((833,(42698280,11068452)),26,17),((834,(42698280,11106062)),27,18),((835,(42698280,14085281)),28,19),((836,(42698280,13175431)),29,20),((837,(42698280,10077177)),30,21),((838,(42698280,10157691)),31,22),((839,(42698280,11545659)),32,23),((840,(42698280,9454564)),33,24),((841,(42698279,8928824)),34,12),((842,(42698279,8603066)),35,13),((843,(42698279,7650410)),36,14),((844,(42698279,12304060)),37,15),((845,(46832228,18920222)),38,29),((846,(46832228,17003213)),39,30),((847,(46832228,14311231)),40,31),((848,(46832228,17290450)),41,32),((849,(46832228,16380600)),42,33),((850,(46832228,13282346)),43,34),((851,(46832228,12756605)),44,35),((852,(46832228,11365804)),45,36),((853,(46832228,14783168)),46,37),((854,(46832227,17139001)),47,25),((855,(46832227,16813243)),48,26),((856,(46832227,13831191)),49,27),((857,(46832227,18238821)),50,28),((858,(51479128,20869935)),51,42),((859,(51479128,19695430)),52,43),((860,(51479128,15532133)),53,44),((861,(51479128,15006392)),54,45),((862,(51479128,12923032)),55,46),((863,(51479128,19105157)),56,47),((864,(51479127,20453831)),57,48),((865,(51479127,19063030)),58,49),((866,(51479127,20204978)),59,50),((867,(51479127,20869935)),60,38),((868,(51479127,20869935)),61,39),((869,(51479127,19253000)),62,40),((870,(51479127,20869935)),63,41),((871,(56234091,16114998)),64,55),((873,(56234090,16114999)),65,57),((874,(56234090,16114999)),66,58),((875,(56234090,16114999)),67,59),((876,(56234090,16114999)),68,60),((877,(56234090,16114999)),69,61),((878,(56234090,16114999)),70,62),((879,(56234090,16114999)),71,63),((880,(56234090,16114999)),72,51),((881,(56234090,16114999)),73,52),((882,(56234090,16114999)),74,53),((883,(56234090,16114999)),75,54),((884,(61210822,11138277)),76,67),((886,(61210822,11138276)),77,69),((887,(61210822,11138276)),78,70),((888,(61210822,11138276)),79,71),((889,(61210822,11138276)),80,72),((890,(61210822,11138276)),81,73),((891,(61210822,11138276)),82,74),((892,(61210822,11138276)),83,75),((893,(61210822,11138276)),84,64),((896,(61210821,11138277)),85,66),((897,(66534640,5814463)),0,79),((899,(66534640,5814463)),0,81),((900,(66534640,5814463)),0,82),((901,(66534640,5814463)),0,83),((906,(66534640,5814463)),0,76),((909,(66534639,5814463)),0,78)]
private def o71q12x70 : List Note := [((819,(38850968,1723887)),4,0),((820,(38850968,814037)),5,0),((822,(38850968,2801305)),7,0),((823,(38850968,4189273)),8,1),((824,(38850968,2098178)),9,0),((826,(38850968,2991275)),11,2),((827,(38850968,3197998)),12,3),((828,(38850968,262597)),13,0),((832,(42698280,10220700)),17,7),((833,(42698280,9310850)),18,8),((834,(42698280,6212596)),19,9),((835,(42698280,9022702)),20,10),((836,(42698280,10410670)),21,11),((837,(42698280,8319575)),22,12),((838,(42698280,4377015)),23,13),((839,(42698280,6483080)),24,14),((840,(42698280,6689803)),25,15),((841,(42698279,6164063)),26,16),((842,(42698279,6845464)),27,4),((843,(42698279,4928455)),28,5),((844,(42698279,7241481)),29,6),((845,(46832228,16155461)),30,20),((846,(46832228,15245611)),31,21),((847,(46832228,12147357)),32,22),((848,(46832228,12227871)),33,23),((849,(46832228,13615839)),34,24),((850,(46832228,11524744)),35,25),((851,(46832228,10999003)),36,26),((852,(46832228,10673245)),37,27),((853,(46832228,9720589)),38,28),((854,(46832227,14374240)),39,29),((855,(46832227,15055641)),40,17),((856,(46832227,13138632)),41,18),((857,(46832227,13176242)),42,19),((858,(51479128,18847678)),43,33),((859,(51479128,17937828)),44,34),((860,(51479128,14839574)),45,35),((861,(51479128,14313833)),46,36),((862,(51479128,12923032)),47,37),((863,(51479128,16340396)),48,38),((864,(51479127,18696229)),49,39),((865,(51479127,18370471)),50,40),((866,(51479127,15388419)),51,41),((867,(51479127,19796049)),52,42),((868,(51479127,20477450)),53,30),((869,(51479127,18560441)),54,31),((870,(51479127,15868459)),55,32),((871,(56234091,16455557)),56,46),((873,(56234090,20554323)),57,48),((874,(56234090,21902996)),58,49),((875,(56234090,20512195)),59,50),((876,(56234090,21654143)),60,51),((877,(56234090,22319100)),61,52),((878,(56234090,22319100)),62,53),((879,(56234090,20702165)),63,54),((880,(56234090,22319100)),64,55),((881,(56234090,22319100)),65,43),((882,(56234090,21144595)),66,44),((883,(56234090,16981298)),67,45),((884,(61210822,17342395)),68,58),((886,(61210822,17342395)),69,60),((887,(61210822,17342395)),70,61),((888,(61210822,17342395)),71,62),((889,(61210822,17342395)),72,63),((890,(61210822,17342395)),73,64),((891,(61210822,17342395)),74,65),((892,(61210822,17342395)),75,66),((893,(61210822,17342395)),76,67),((896,(61210821,17342395)),77,57),((897,(66534640,12018586)),78,70),((899,(66534640,12018586)),79,72),((900,(66534640,12018586)),80,73),((901,(66534640,12018586)),81,74),((906,(66534640,12018586)),82,77),((909,(66534639,12018586)),83,69),((910,(72349104,6204127)),0,80),((919,(72349103,6204127)),0,83),((922,(72349103,6204127)),0,79)]
private def o71q12x71 : List Note := [((832,(42698280,6955018)),9,4),((833,(42698280,4863923)),10,5),((834,(42698280,2609168)),11,0),((835,(42698280,5757020)),12,6),((836,(42698280,5963743)),13,7),((837,(42698280,3028342)),14,8),((838,(42698280,69546)),15,0),((839,(42698280,2036153)),16,0),((840,(42698280,1510412)),17,0),((841,(42698279,4489632)),18,1),((842,(42698279,3579782)),19,2),((843,(42698279,827947)),20,0),((844,(42698279,5567050)),21,3),((845,(46832228,12889779)),22,13),((846,(46832228,10798684)),23,14),((847,(46832228,6856124)),24,15),((848,(46832228,8962189)),25,16),((849,(46832228,9168912)),26,17),((850,(46832228,8643171)),27,18),((851,(46832228,9324572)),28,19),((852,(46832228,7407563)),29,20),((853,(46832228,9720589)),30,21),((854,(46832227,12699809)),31,9),((855,(46832227,11789959)),32,10),((856,(46832227,8691705)),33,11),((857,(46832227,11501811)),34,12),((858,(51479128,15581996)),35,26),((859,(51479128,13490901)),36,27),((860,(51479128,12965160)),37,28),((861,(51479128,12639402)),38,29),((862,(51479128,9657350)),39,30),((863,(51479128,16340396)),40,31),((864,(51479127,17021798)),41,32),((865,(51479127,15104789)),42,33),((866,(51479127,15142399)),43,34),((867,(51479127,18121618)),44,22),((868,(51479127,17211768)),45,23),((869,(51479127,14113514)),46,24),((870,(51479127,14194028)),47,25),((871,(56234091,14781126)),48,39),((873,(56234090,20554323)),49,41),((874,(56234090,20228565)),50,42),((875,(56234090,17246513)),51,43),((876,(56234090,21654143)),52,44),((877,(56234090,22335544)),53,45),((878,(56234090,20418535)),54,46),((879,(56234090,17726553)),55,47),((880,(56234090,20705772)),56,35),((881,(56234090,19795922)),57,36),((882,(56234090,16697668)),58,37),((883,(56234090,16171927)),59,38),((884,(61210822,22148520)),60,51),((886,(61210822,23955425)),61,53),((887,(61210822,23955425)),62,54),((888,(61210822,22338490)),63,55),((889,(61210822,23955425)),64,56),((890,(61210822,23955425)),65,57),((891,(61210822,22780920)),66,58),((892,(61210822,18617623)),67,59),((893,(61210822,18091882)),68,48),((896,(61210821,23539321)),69,50),((897,(66534640,18631634)),70,63),((899,(66534640,18631634)),71,65),((900,(66534640,18631634)),72,66),((901,(66534640,18631634)),73,67),((906,(66534640,18631633)),74,60),((909,(66534639,18631634)),75,62),((910,(72349104,12817179)),76,73),((919,(72349103,12817179)),77,70),((922,(72349103,12817179)),78,72)]
private def o71q12x72 : List Note := [((832,(42698280,2584998)),1,0),((833,(42698280,2791721)),2,0),((836,(42698280,1593723)),5,0),((837,(42698280,956140)),6,0),((841,(42698279,119612)),10,0),((842,(42698279,1507580)),11,0),((845,(46832228,8519759)),14,4),((846,(46832228,8726482)),15,5),((847,(46832228,5791081)),16,6),((848,(46832228,2832285)),17,7),((849,(46832228,4798892)),18,8),((850,(46832228,4273151)),19,9),((851,(46832228,7252370)),20,10),((852,(46832228,6342520)),21,11),((853,(46832228,3590685)),22,12),((854,(46832227,8329789)),23,13),((855,(46832227,9717757)),24,1),((856,(46832227,7626662)),25,2),((857,(46832227,5371907)),26,3),((858,(51479128,11211976)),27,17),((859,(51479128,11418699)),28,18),((860,(51479128,10892958)),29,19),((861,(51479128,11574359)),30,20),((862,(51479128,9657350)),31,21),((863,(51479128,11970376)),32,22),((864,(51479127,14949596)),33,23),((865,(51479127,14039746)),34,24),((866,(51479127,10941492)),35,25),((867,(51479127,13751598)),36,26),((868,(51479127,15139566)),37,14),((869,(51479127,13048471)),38,15),((870,(51479127,9105911)),39,16),((871,(56234091,14781126)),40,30),((873,(56234090,18482121)),41,32),((874,(56234090,19163522)),42,33),((875,(56234090,17246513)),43,34),((876,(56234090,17284123)),44,35),((877,(56234090,20263342)),45,36),((878,(56234090,19353492)),46,37),((879,(56234090,16255238)),47,38),((880,(56234090,16335752)),48,39),((881,(56234090,17723720)),49,27),((882,(56234090,15632625)),50,28),((883,(56234090,15106884)),51,29),((884,(61210822,22148520)),52,42),((886,(61210822,23574098)),53,44),((887,(61210822,24255499)),54,45),((888,(61210822,22338490)),55,46),((889,(61210822,19646508)),56,47),((890,(61210822,22625727)),57,48),((891,(61210822,21715877)),58,49),((892,(61210822,18617623)),59,50),((893,(61210822,18091882)),60,51),((896,(61210821,22474278)),61,41),((897,(66534640,25528294)),62,54),((899,(66534640,25528294)),63,56),((900,(66534640,25528294)),64,57),((901,(66534640,24353789)),65,58),((906,(66534640,25112189)),66,61),((909,(66534639,25528294)),67,53),((910,(72349104,19713857)),68,64),((919,(72349103,19713857)),69,67),((922,(72349103,19713857)),70,63)]
private def o71q12x73 : List Note := [((845,(46832228,5790167)),7,1),((846,(46832228,5996890)),8,2),((847,(46832228,3061489)),9,0),((848,(46832228,2832285)),10,0),((849,(46832228,4798892)),11,3),((850,(46832228,4161309)),12,4),((854,(46832227,3324781)),16,5),((855,(46832227,4712749)),17,6),((856,(46832227,2621654)),18,0),((857,(46832227,2642315)),19,0),((858,(51479128,11211976)),20,7),((859,(51479128,11418699)),21,8),((860,(51479128,8483298)),22,9),((861,(51479128,4184608)),23,10),((862,(51479128,2267599)),24,11),((863,(51479128,6965368)),25,12),((864,(51479127,9944588)),26,13),((865,(51479127,9034738)),27,14),((866,(51479127,6282903)),28,15),((867,(51479127,11022006)),29,16),((868,(51479127,12409974)),30,17),((869,(51479127,10318879)),31,18),((870,(51479127,8064124)),32,19),((871,(56234091,7391375)),33,20),((873,(56234090,13477113)),34,22),((874,(56234090,14158514)),35,23),((875,(56234090,12241505)),36,24),((876,(56234090,14554531)),37,25),((877,(56234090,17533750)),38,26),((878,(56234090,16623900)),39,27),((879,(56234090,13525646)),40,28),((880,(56234090,16335752)),41,29),((881,(56234090,17723720)),42,30),((882,(56234090,15632625)),43,31),((883,(56234090,11690065)),44,32),((884,(61210822,17143512)),45,33),((886,(61210822,20844506)),46,34),((887,(61210822,21525907)),47,35),((888,(61210822,19608898)),48,36),((889,(61210822,19646508)),49,37),((890,(61210822,22625727)),50,38),((891,(61210822,21715877)),51,39),((892,(61210822,18617623)),52,40),((893,(61210822,10702131)),53,41),((896,(61210821,17469270)),54,44),((897,(66534640,24163819)),55,45),((899,(66534640,25589397)),56,46),((900,(66534640,26270798)),57,47),((901,(66534640,24353789)),58,48),((906,(66534640,20107181)),59,53),((909,(66534639,24489577)),60,54),((910,(72349104,27052947)),61,55),((919,(72349103,26636843)),62,59),((922,(72349103,27052947)),63,60)]
private def o71q12x74 : List Note := [((845,(46832228,725306)),1,0),((846,(46832228,2691913)),2,0),((847,(46832228,2054330)),3,0),((850,(46832228,856332)),6,0),((855,(46832227,1407772)),8,0),((856,(46832227,1614495)),9,0),((858,(51479128,6147115)),11,4),((859,(51479128,8113722)),12,5),((860,(51479128,7476139)),13,6),((861,(51479128,3177449)),14,0),((862,(51479128,2267599)),15,0),((863,(51479128,1900507)),16,0),((864,(51479127,6639611)),17,7),((865,(51479127,8027579)),18,8),((866,(51479127,5936484)),19,9),((867,(51479127,5957145)),20,10),((868,(51479127,9104997)),21,1),((869,(51479127,9311720)),22,2),((870,(51479127,6376319)),23,3),((871,(56234091,7391375)),24,14),((873,(56234090,10172136)),25,16),((874,(56234090,13151355)),26,17),((875,(56234090,12241505)),27,18),((876,(56234090,9489670)),28,19),((877,(56234090,14228773)),29,20),((878,(56234090,15616741)),30,21),((879,(56234090,13525646)),31,22),((880,(56234090,11270891)),32,23),((881,(56234090,14418743)),33,11),((882,(56234090,14625466)),34,12),((883,(56234090,11690065)),35,13),((884,(61210822,17143512)),36,26),((886,(61210822,17539529)),37,28),((887,(61210822,20518748)),38,29),((888,(61210822,19608898)),39,30),((889,(61210822,14581647)),40,31),((890,(61210822,19320750)),41,32),((891,(61210822,20708718)),42,33),((892,(61210822,18617623)),43,34),((893,(61210822,10702131)),44,35),((896,(61210821,16462111)),45,25),((897,(66534640,24163819)),46,38),((899,(66534640,22284420)),47,40),((900,(66534640,25263639)),48,41),((901,(66534640,24353789)),49,42),((906,(66534640,20107181)),50,45),((909,(66534639,23482418)),51,37),((910,(72349104,28418064)),52,48),((919,(72349103,26636843)),53,51),((922,(72349103,27736663)),54,47),((932,(102357241,5006539)),0,54)]
private def o71q12x75 : List Note := [((858,(51479128,3374619)),7,0),((859,(51479128,4496920)),8,4),((860,(51479128,1783529)),9,0),((861,(51479128,1586198)),10,0),((863,(51479128,1900507)),12,0),((864,(51479127,5048360)),13,5),((865,(51479127,5255083)),14,6),((866,(51479127,2319682)),15,0),((867,(51479127,4365894)),16,1),((868,(51479127,6332501)),17,2),((869,(51479127,5694918)),18,3),((870,(51479127,683709)),19,0),((871,(56234091,5800124)),20,11),((873,(56234090,10172136)),21,13),((874,(56234090,11560104)),22,14),((875,(56234090,9469009)),23,15),((876,(56234090,9489670)),24,16),((877,(56234090,12637522)),25,17),((878,(56234090,12844245)),26,18),((879,(56234090,9908844)),27,19),((880,(56234090,9679640)),28,7),((881,(56234090,11646247)),29,8),((882,(56234090,11008664)),30,9),((883,(56234090,6709974)),31,10),((884,(61210822,15552261)),32,23),((886,(61210822,17539529)),33,25),((887,(61210822,18927497)),34,26),((888,(61210822,16836402)),35,27),((889,(61210822,14581647)),36,28),((890,(61210822,17729499)),37,29),((891,(61210822,17936222)),38,30),((892,(61210822,15000821)),39,31),((893,(61210822,10702131)),40,20),((896,(61210821,16462111)),41,22),((897,(66534640,22572568)),42,35),((899,(66534640,22284420)),43,37),((900,(66534640,23672388)),44,38),((901,(66534640,21581293)),45,39),((906,(66534640,20107181)),46,32),((909,(66534639,23482418)),47,34),((910,(72349104,26826813)),48,45),((919,(72349103,26636843)),49,42),((922,(72349103,27736663)),50,44),((932,(102357241,6697414)),51,48)]
private def o71q12x76 : List Note := [((859,(51479128,439218)),2,0),((864,(51479127,990658)),6,0),((865,(51479127,2957265)),7,0),((866,(51479127,2319682)),8,0),((868,(51479127,2274799)),10,0),((869,(51479127,3397100)),11,0),((870,(51479127,683709)),12,0),((871,(56234091,5800124)),13,4),((873,(56234090,6114434)),14,5),((874,(56234090,9262286)),15,6),((875,(56234090,9469009)),16,7),((876,(56234090,3982541)),17,8),((877,(56234090,8579820)),18,9),((878,(56234090,10546427)),19,10),((879,(56234090,9908844)),20,11),((880,(56234090,4172511)),21,12),((881,(56234090,7588545)),22,1),((882,(56234090,8710846)),23,2),((883,(56234090,5997455)),24,3),((884,(61210822,15552261)),25,15),((886,(61210822,13481827)),26,17),((887,(61210822,16629679)),27,18),((888,(61210822,16836402)),28,19),((889,(61210822,9074518)),29,20),((890,(61210822,13671797)),30,21),((891,(61210822,15638404)),31,22),((892,(61210822,15000821)),32,23),((893,(61210822,10702131)),33,24),((896,(61210821,14164293)),34,14),((897,(66534640,22572568)),35,27),((899,(66534640,18226718)),36,29),((900,(66534640,21374570)),37,30),((901,(66534640,21581293)),38,31),((906,(66534640,20107181)),39,34),((909,(66534639,21184600)),40,26),((910,(72349104,26826813)),41,37),((919,(72349103,26636843)),42,40),((922,(72349103,25438845)),43,36),((932,(102357241,6697414)),44,43)]
private def o71q12x77 : List Note := [((865,(51479127,931714)),3,0),((868,(51479127,249248)),5,0),((871,(56234091,4618879)),8,0),((873,(56234090,6114434)),9,2),((874,(56234090,8081041)),10,3),((875,(56234090,7443458)),11,4),((876,(56234090,3982541)),12,0),((877,(56234090,7398575)),13,5),((878,(56234090,8520876)),14,6),((879,(56234090,5807485)),15,7),((880,(56234090,2991266)),16,0),((881,(56234090,5562994)),17,1),((882,(56234090,4609487)),18,0),((883,(56234090,4412156)),19,0),((884,(61210822,14371016)),20,11),((886,(61210822,13481827)),21,13),((887,(61210822,15448434)),22,14),((888,(61210822,14810851)),23,15),((889,(61210822,9074518)),24,16),((890,(61210822,12490552)),25,17),((891,(61210822,13612853)),26,18),((892,(61210822,10899462)),27,19),((893,(61210822,10702131)),28,8),((896,(61210821,14164293)),29,10),((897,(66534640,21391323)),30,23),((899,(66534640,18226718)),31,25),((900,(66534640,20193325)),32,26),((901,(66534640,19555742)),33,27),((906,(66534640,20107181)),34,20),((909,(66534639,21184600)),35,22),((910,(72349104,25645568)),36,33),((919,(72349103,26636843)),37,30),((922,(72349103,25438845)),38,32),((932,(102357241,6697414)),39,36)]
private def o71q12x78 : List Note := [((873,(56234090,1454275)),4,0),((874,(56234090,3420882)),5,0),((875,(56234090,2783299)),6,0),((876,(56234090,1707125)),7,0),((877,(56234090,5123159)),8,0),((878,(56234090,6245460)),9,1),((879,(56234090,3532069)),10,0),((880,(56234090,2991266)),11,0),((881,(56234090,5562994)),12,2),((882,(56234090,4609487)),13,0),((884,(61210822,9710857)),15,3),((886,(61210822,11206411)),16,4),((887,(61210822,13173018)),17,5),((888,(61210822,12535435)),18,6),((889,(61210822,9074518)),19,7),((890,(61210822,12490552)),20,8),((891,(61210822,13612853)),21,9),((892,(61210822,10899462)),22,10),((893,(61210822,5526349)),23,11),((896,(61210821,9504134)),24,14),((897,(66534640,19115907)),25,15),((899,(66534640,18226718)),26,16),((900,(66534640,20193325)),27,17),((901,(66534640,19555742)),28,18),((906,(66534640,15447022)),29,23),((909,(66534639,18909184)),30,24),((910,(72349104,25645568)),31,25),((919,(72349103,24361427)),32,29),((922,(72349103,25438845)),33,30),((932,(102357241,6697414)),34,32)]
private def o71q12x79 : List Note := [((873,(56234090,1454275)),1,0),((874,(56234090,2576576)),2,0),((876,(56234090,1707125)),4,0),((877,(56234090,4278853)),5,0),((878,(56234090,3325346)),6,0),((880,(56234090,2146960)),8,0),((881,(56234090,2642880)),9,0),((884,(61210822,8866551)),11,3),((886,(61210822,11206411)),12,5),((887,(61210822,12328712)),13,6),((888,(61210822,9615321)),14,7),((889,(61210822,9074518)),15,8),((890,(61210822,11646246)),16,9),((891,(61210822,10692739)),17,10),((892,(61210822,5086634)),18,0),((893,(61210822,5526349)),19,0),((896,(61210821,9504134)),20,2),((897,(66534640,18271601)),21,14),((899,(66534640,18226718)),22,16),((900,(66534640,19349019)),23,17),((901,(66534640,16635628)),24,18),((906,(66534640,15447022)),25,11),((909,(66534639,18909184)),26,13),((910,(72349104,24801262)),27,24),((919,(72349103,24361427)),28,21),((922,(72349103,25438845)),29,23),((932,(102357241,6697414)),30,27)]
private def o71q12x80 : List Note := [((874,(56234090,816692)),2,0),((877,(56234090,1069542)),4,0),((878,(56234090,1565462)),5,0),((884,(61210822,8866551)),8,2),((886,(61210822,7997100)),9,3),((887,(61210822,10568828)),10,4),((888,(61210822,9615321)),11,5),((889,(61210822,2312656)),12,0),((890,(61210822,8436935)),13,6),((891,(61210822,8932855)),14,7),((892,(61210822,5086634)),15,0),((893,(61210822,5526349)),16,0),((896,(61210821,7744250)),17,1),((897,(66534640,18271601)),18,10),((899,(66534640,15017407)),19,12),((900,(66534640,17589135)),20,13),((901,(66534640,16635628)),21,14),((906,(66534640,15447022)),22,17),((909,(66534639,17149300)),23,9),((910,(72349104,24801262)),24,20),((919,(72349103,24361427)),25,23),((922,(72349103,23678961)),26,19),((932,(102357241,6697414)),27,26)]
private def o71q12x81 : List Note := [((884,(61210822,6790743)),4,0),((886,(61210822,7997100)),5,2),((887,(61210822,8493020)),6,3),((888,(61210822,4646799)),7,0),((889,(61210822,2312656)),8,0),((890,(61210822,6361127)),9,0),((891,(61210822,3964333)),10,0),((893,(61210822,5526349)),12,0),((896,(61210821,7744250)),13,1),((897,(66534640,16195793)),14,7),((899,(66534640,15017407)),15,9),((900,(66534640,15513327)),16,10),((901,(66534640,11667106)),17,11),((906,(66534640,15447022)),18,4),((909,(66534639,17149300)),19,6),((910,(72349104,22725454)),20,17),((919,(72349103,24361427)),21,14),((922,(72349103,23678961)),22,16),((932,(102357241,6697414)),23,20)]
private def o71q12x82 : List Note := [((884,(61210822,3890377)),1,0),((886,(61210822,5612357)),2,0),((887,(61210822,6108277)),3,0),((888,(61210822,2262056)),4,0),((889,(61210822,2312656)),5,0),((890,(61210822,6361127)),6,0),((891,(61210822,3964333)),7,0),((896,(61210821,4843884)),9,0),((897,(66534640,13811050)),10,1),((899,(66534640,15017407)),11,2),((900,(66534640,15513327)),12,3),((901,(66534640,11667106)),13,4),((906,(66534640,12546656)),14,8),((909,(66534639,14764557)),15,9),((910,(72349104,22725454)),16,10),((919,(72349103,21976684)),17,14),((922,(72349103,23678961)),18,15),((932,(102357241,6697414)),19,17)]
private def o71q12x83 : List Note := [((884,(61210822,3890377)),1,0),((886,(61210822,610379)),2,0),((887,(61210822,4658850)),3,0),((888,(61210822,2262056)),4,0),((890,(61210822,1359149)),6,0),((891,(61210822,2514906)),7,0),((896,(61210821,3394457)),8,0),((897,(66534640,13811050)),9,3),((899,(66534640,10015429)),10,5),((900,(66534640,14063900)),11,6),((901,(66534640,11667106)),12,7),((906,(66534640,12546656)),13,8),((909,(66534639,13315130)),14,2),((910,(72349104,22725454)),15,11),((919,(72349103,21976684)),16,14),((922,(72349103,22229534)),17,10),((932,(102357241,6697414)),18,17)]
private def o71q12x84 : List Note := [((884,(61210822,997663)),1,0),((886,(61210822,610379)),2,0),((887,(61210822,1766136)),3,0),((896,(61210821,3394457)),7,0),((897,(66534640,10918336)),8,4),((899,(66534640,10015429)),9,5),((900,(66534640,11171186)),10,6),((901,(66534640,7018983)),11,0),((906,(66534640,12546656)),12,1),((909,(66534639,13315130)),13,3),((910,(72349104,19832740)),14,11),((919,(72349103,21976684)),15,8),((922,(72349103,22229534)),16,10),((932,(102357241,6697414)),17,14)]
private def o71q12x85 : List Note := [((884,(61210822,997663)),1,0),((897,(66534640,10918336)),5,3),((899,(66534640,3974282)),6,0),((900,(66534640,7618635)),7,0),((901,(66534640,7018983)),8,0),((906,(66534640,12546656)),9,4),((909,(66534639,9762579)),10,2),((910,(72349104,19832740)),11,7),((919,(72349103,21976684)),12,10),((922,(72349103,18676983)),13,6),((932,(102357241,6697414)),14,13)]
private def o71q12x86 : List Note := [((897,(66534640,10402713)),2,1),((899,(66534640,3974282)),3,0),((900,(66534640,7618635)),4,0),((901,(66534640,7018983)),5,0),((906,(66534640,7403249)),6,0),((909,(66534639,9246956)),7,0),((910,(72349104,19832740)),8,2),((919,(72349103,21461061)),9,6),((922,(72349103,18676983)),10,7),((932,(102357241,6697414)),11,9)]
private def o71q12x87 : List Note := [((897,(66534640,5774929)),1,0),((899,(66534640,3974282)),2,0),((900,(66534640,7618635)),3,0),((901,(66534640,7018983)),4,0),((909,(66534639,4619172)),6,0),((910,(72349104,19832740)),7,1),((919,(72349103,16833277)),8,5),((922,(72349103,18676983)),9,6),((932,(102357241,6697414)),10,8)]
private def o71q12x88 : List Note := [((897,(66534640,4019520)),1,0),((899,(66534640,3974282)),2,0),((900,(66534640,5863226)),3,0),((901,(66534640,2378024)),4,0),((909,(66534639,4619172)),5,0),((910,(72349104,18077331)),6,4),((919,(72349103,16833277)),7,1),((922,(72349103,18676983)),8,3),((932,(102357241,6697414)),9,6)]
private def o71q12x89 : List Note := [((897,(66534640,4019520)),1,0),((900,(66534640,3374630)),3,0),((901,(66534640,2378024)),4,0),((909,(66534639,2130576)),5,0),((910,(72349104,18077331)),6,3),((919,(72349103,16833277)),7,5),((922,(72349103,16188387)),8,2),((932,(102357241,6697414)),9,8)]
private def o71q12x90 : List Note := [((897,(66534640,1133970)),1,0),((900,(66534640,489080)),2,0),((909,(66534639,2130576)),4,0),((910,(72349104,15191781)),5,3),((919,(72349103,16833277)),6,1),((922,(72349103,16188387)),7,2),((932,(102357241,6697414)),8,5)]
private def o71q12x91 : List Note := [((900,(66534640,489080)),2,0),((910,(72349104,15191781)),4,1),((919,(72349103,13090098)),5,0),((922,(72349103,16188387)),6,3),((932,(102357241,6697414)),7,5)]
private def o71q12x92 : List Note := [((910,(72349104,15191781)),2,1),((919,(72349103,13090098)),3,0),((922,(72349103,4503838)),4,0),((932,(102357241,6697414)),5,4)]
private def o71q12x93 : List Note := [((910,(72349104,12725387)),1,0),((919,(72349103,13090098)),2,0),((922,(72349103,4503838)),3,0),((932,(102357241,6697414)),4,1)]
private def o71q12x94 : List Note := [((910,(72349104,12725387)),1,0),((919,(72349103,9249729)),2,0),((922,(72349103,4503838)),3,0),((932,(102357241,6697414)),4,2)]
private def o71q12x95 : List Note := [((910,(72349104,5854769)),1,0),((919,(72349103,9249729)),2,0),((922,(72349103,4503838)),3,0),((932,(102357241,6697414)),4,1)]
private def o71q12x96 : List Note := [((910,(72349104,5854769)),1,0),((919,(72349103,8011313)),2,0),((922,(72349103,4503838)),3,0),((932,(102357241,6697414)),4,2)]
private def o71q12x97 : List Note := [((910,(72349104,5854769)),1,0),((919,(72349103,2634163)),2,0),((922,(72349103,4503838)),3,0),((932,(102357241,6697414)),4,2)]
private def o71q12x98 : List Note := [((910,(72349104,3109018)),1,0),((919,(72349103,2634163)),2,0),((922,(72349103,4503838)),3,0),((932,(102357241,6697414)),4,1)]
private def o71q12x99 : List Note := [((910,(72349104,3109018)),1,0),((919,(72349103,2634163)),2,0),((932,(102357241,6697414)),4,3)]
private def o71q12x100 : List Note := [((919,(72349103,2634163)),2,0),((932,(102357241,6697414)),3,1)]
private def o71q12x101 : List Note := [((919,(72349103,1179360)),1,0),((932,(102357241,6697414)),2,1)]
private def o71q12x102 : List Note := [((932,(102357241,6697414)),2,1)]
private def o71q12x103 : List Note := [((932,(102357241,6697414)),1,0)]
private def o71q12x104 : List Note := [((932,(102357241,6697414)),1,0)]
private def o71q12x105 : List Note := [((932,(102357241,6697414)),1,0)]
private def o71q12x106 : List Note := [((932,(102357241,6697414)),1,0)]
private def o71q12x107 : List Note := [((932,(102357241,6697414)),1,0)]
private def o71q12x108 : List Note := [((932,(102357241,6697414)),1,0)]
private def o71q12x109 : List Note := [((932,(102357241,6697414)),1,0)]
private def o71q12x110 : List Note := [((932,(102357241,6697414)),1,0)]
private def o71q12x111 : List Note := [((932,(102357241,6697414)),1,0)]
private def o71q12x112 : List Note := [((932,(102357241,6697414)),1,0)]
private def o71q12x113 : List Note := [((932,(102357241,6697414)),1,0)]
private def o71q12x114 : List Note := [((932,(102357241,6697414)),1,0)]
private def o71q12x115 : List Note := [((932,(102357241,6697414)),1,0)]
private def o71q12x116 : List Note := [((932,(102357241,6697414)),1,0)]
private def o71q12x117 : List Note := [((932,(102357241,6697414)),1,0)]
private def o71q12x118 : List Note := [((932,(102357241,6697414)),1,0)]
private def o71q12x119 : List Note := [((932,(102357241,6697414)),1,0)]
private def o71q12x120 : List Note := [((932,(102357241,6697414)),1,0)]
private def o71q12x121 : List Note := [((932,(102357241,6697414)),1,0)]
private def o71q12x122 : List Note := [((932,(102357241,6697414)),1,0)]
private def o71q12x123 : List Note := [((932,(102357241,6697414)),1,0)]
private def o71q12x124 : List Note := [((932,(102357241,6697414)),1,0)]
private def o71q12x125 : List Note := [((932,(102357241,6697414)),1,0)]
private def o71q12x126 : List Note := [((932,(102357241,6697414)),1,0)]
private def o71q12x127 : List Note := [((932,(102357241,6697414)),1,0)]
private def o71q12x128 : List Note := [((932,(102357241,6697414)),1,0)]
private def o71q12x129 : List Note := [((932,(102357241,6697414)),1,0)]
private def o71q12x130 : List Note := [((932,(102357241,6697414)),1,0)]
private def o71q12x131 : List Note := [((932,(102357241,6697414)),1,0)]
def plan71q12 : List Round := [(10,o71q12x0),(61,o71q12x1),(119,o71q12x2),(348,o71q12x3),(543,o71q12x4),(1166,o71q12x5),(2947,o71q12x6),(3848,o71q12x7),(7809,o71q12x8),(11774,o71q12x9),(14245,o71q12x10),(20332,o71q12x11),(32877,o71q12x12),(50489,o71q12x13),(57691,o71q12x14),(83963,o71q12x15),(105882,o71q12x16),(118326,o71q12x17),(162292,o71q12x18),(197743,o71q12x19),(261426,o71q12x20),(368872,o71q12x21),(433585,o71q12x22),(468962,o71q12x23),(546165,o71q12x24),(588159,o71q12x25),(679364,o71q12x26),(1083936,o71q12x27),(1227083,o71q12x28),(1467814,o71q12x29),(1555421,o71q12x30),(2053685,o71q12x31),(2166190,o71q12x32),(2531555,o71q12x33),(2941299,o71q12x34),(3240818,o71q12x35),(3732271,o71q12x36),(4277607,o71q12x37),(4472013,o71q12x38),(5545264,o71q12x39),(5781200,o71q12x40),(6275577,o71q12x41),(6534330,o71q12x42),(8258831,o71q12x43),(10304056,o71q12x44),(11063491,o71q12x45),(11458577,o71q12x46),(12280398,o71q12x47),(13595036,o71q12x48),(14055844,o71q12x49),(16538025,o71q12x50),(18176960,o71q12x51),(19934794,o71q12x52),(21817143,o71q12x53),(22473252,o71q12x54),(24530581,o71q12x55),(25978498,o71q12x56),(26726033,o71q12x57),(30708545,o71q12x58),(37011975,o71q12x59),(38978966,o71q12x60),(39991354,o71q12x61),(42075163,o71q12x62),(50015053,o71q12x63),(53741324,o71q12x64),(60409697,o71q12x65),(61814515,o71q12x66),(64697512,o71q12x67),(69209634,o71q12x68),(75588028,o71q12x69),(80653661,o71q12x70),(85969737,o71q12x71),(89656928,o71q12x72),(95408521,o71q12x73),(103502487,o71q12x74),(107737340,o71q12x75),(116595554,o71q12x76),(128423603,o71q12x77),(130893217,o71q12x78),(143779788,o71q12x79),(146467188,o71q12x80),(154755766,o71q12x81),(160473625,o71q12x82),(169345680,o71q12x83),(181741270,o71q12x84),(188188231,o71q12x85),(191475284,o71q12x86),(198178383,o71q12x87),(219346552,o71q12x88),(234371394,o71q12x89),(242166869,o71q12x90),(258339575,o71q12x91),(266723142,o71q12x92),(279679019,o71q12x93),(307000902,o71q12x94),(311742141,o71q12x95),(356925699,o71q12x96),(373025107,o71q12x97),(401060175,o71q12x98),(418622279,o71q12x99),(436754938,o71q12x100),(442928057,o71q12x101),(461840496,o71q12x102),(494699149,o71q12x103),(515237580,o71q12x104),(536408990,o71q12x105),(543609010,o71q12x106),(565644440,o71q12x107),(588343089,o71q12x108),(603850478,o71q12x109),(611718133,o71q12x110),(660550758,o71q12x111),(703429984,o71q12x112),(712250315,o71q12x113),(730139562,o71q12x114),(757602647,o71q12x115),(785833279,o71q12x116),(795416501,o71q12x117),(854769496,o71q12x118),(875272801,o71q12x119),(906716613,o71q12x120),(949950439,o71q12x121),(1006145595,o71q12x122),(1052867449,o71q12x123),(1113536148,o71q12x124),(1163928766,o71q12x125),(1202831123,o71q12x126),(1242700611,o71q12x127),(1269825410,o71q12x128),(1325404700,o71q12x129),(1368271485,o71q12x130),(1397421386,o71q12x131)]
end PrimeFourthUniversal.Cross.Net.Local

namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good6q12 : Segment.Describes 6 13 1330644130 1417710524 9 (result 6 13 plan6q12).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local

namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good71q12 : Segment.Describes 71 13 1330644130 1417710524 9 (result 71 13 plan71q12).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local

namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem value12 : ones 6697414 (unionWord (result 6 13 plan6q12).2 (result 71 13 plan71q12).2)=6663529 := by decide +kernel
end PrimeFourthUniversal.Cross.Net.Local

namespace PrimeFourthUniversal.Cross.Split87
open Net Net.Local Finset
open scoped Classical
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem actual12 : ((range 6697414).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(1330644130+(13*i+12))+87))).card=6663529 := by
  calc
    _ = _ := Segment.class_count (M:=13) (L:=1330644130) (R:=1417710524) (t:=12) (j:=6) (k:=71) (r:=87) (len:=6697414)
      (by decide) (by decide) good6q12 good71q12 (by decide +kernel) (by intro i h;omega)
      (by decide) (by decide +kernel) (by decide)
    _ = _ := value12
end PrimeFourthUniversal.Cross.Split87

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H4_R1.H4 := PrimeFourthUniversal.Cross.Split87.actual12
