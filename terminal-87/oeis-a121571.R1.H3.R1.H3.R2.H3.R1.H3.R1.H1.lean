import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1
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

private def readVar : ℕ → ℕ → ℕ × ℕ
  | 0, s => (s % 128, s >>> 8)
  | n+1, s =>
    if s % 256 < 128 then (s % 128,s >>> 8) else
      let v := readVar n (s >>> 8)
      (s % 128 + 128*v.1,v.2)

private def deltaField (format s old : ℕ) : ℕ × ℕ :=
  let code := format % 256
  let v := if code < 64 then (s % (2^code),s >>> code)
    else if code = 64 then readVar 5 s
    else if s%2 = 0 then (format / 256,s >>> 1)
    else let w := code-65; ((s >>> 1) % (2^w),s >>> (w+1))
  (if v.1%2=0 then old+v.1/2 else old-(v.1/2+1),v.2)

private def unpackFrom (a b c d e : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List Note
  | 0,_,_,_,_,_,_ => []
  | n+1,s,x,lo,len,l,r =>
    let X := deltaField a s x
    let A := deltaField b X.2 lo
    let B := deltaField c A.2 len
    let I := deltaField d B.2 l
    let J := deltaField e I.2 r
    ((X.1,(A.1,B.1)),I.1,J.1) :: unpackFrom a b c d e n J.2 X.1 A.1 B.1 I.1 J.1

def unpackNotes (n a b c d e s : ℕ) : List Note := unpackFrom a b c d e n s 0 0 0 0 0

end PrimeFourthUniversal.Cross.Net.Local
/-! Expose the exact representation cardinality of each arithmetic progression in this subtotal. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H1_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

def H1 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+0))+87))).card=6626818

def H2 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+1))+87))).card=6655156

def H3 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+2))+87))).card=6682928

private theorem add_counts {v0 v1 v2 : ℕ} (p0 : v0=6626818) (p1 : v1=6655156) (p2 : v2=6682928) : v0+v1+v2=19964902 := by omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3
  exact add_counts (v0:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+0))+87))).card) (v1:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+1))+87))).card) (v2:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+2))+87))).card) h1 h2 h3
end OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H1_R1
namespace PrimeFourthUniversal.Cross.Net.Local
private def o6q0x0 : List Note := unpackNotes 2 71 0 2 2 2 0x92e94
private def o6q0x1 : List Note := unpackNotes 15 582 69 68 68 68 0x95d5d01c1c865000000000001e9752a81
private def o6q0x2 : List Note := unpackNotes 27 582 70 70 582 70 0x3416e594504305040a08141028205ec0be8a185040a08ac1091411aee1b2000143000000001830500108ba8281
private def o6q0x3 : List Note := unpackNotes 37 582 71 71 583 582 0x31038f6c35810d60c6d0a0c0200400801048109011ae726a4005e000000a0c00120902a226408060601418100401004010040100401005942ea08281
private def o6q0x4 : List Note := unpackNotes 42 582 71 72 584 582 0xdc981954a8283004120212011cc7abf136b0180014180000090483514800bc00018001418002412054b264080603005060401004010040100401004015085d410281
private def o6q0x5 : List Note := unpackNotes 44 582 72 73 584 582 0x8c69d275a6b6019500a060120907223b89a0ac0028180000030904835124a40002f00003002818002412064951902008060180080200802008020080200ac20ba820281
private def o6q0x6 : List Note := unpackNotes 44 582 72 74 579 582 0x311075a6b6150050300904839006e2682b000503000001200c483510a5200017800000c0012090325546408020180600200802008020080200802e14175040281
private def o6q0x7 : List Note := unpackNotes 44 582 72 75 579 581 0x7f5a6d42a0050300006240d03d7134000028180003000024014529000003000000140c002412049ba8c82010080281820100804020100804060061274175080281
private def o6q0x8 : List Note := unpackNotes 44 582 72 76 579 582 0x18800eb4d6c2a00281804800c483907eb89a0ac0005030000300024120d46d2520000032f00000050300048240c9234640802018060020080200802008020080295d05d4100281
private def o6q0x9 : List Note := unpackNotes 44 582 72 76 579 582 0x620bdad35b0a800a06012003120e4642e2682b000140c0000c00090483523e9480005e00000300048240ca5446408020180600200802008020080200802e2105d4100281
private def o6q0x10 : List Note := unpackNotes 44 582 72 77 579 582 0x1885c35a6b615000a060120018907221ab89b5800002818000009000c48352504a4005e00000030002818002412054e151902018006000503020080200802008020080200a2320ba8200281
private def o6q0x11 : List Note := unpackNotes 44 582 72 77 579 581 0x1fcd69b50a80050300001890348f9713400000a060006000002403814a400006000000005030009048128848c820100800a0608040201008040201018006186d05d4200281
private def o6q0x12 : List Note := unpackNotes 44 582 72 78 579 581 0x45ed69b500065400140c00240d1b72e26800000a0600000024021f2520000000000140c002412000624c2e8c8201008005030402010080402010080c00184f020ba8400281
private def o6q0x13 : List Note := unpackNotes 44 582 72 78 579 582 0x311b035a6b6000ca8002818048241c90b17136b00000281800000904835309a5200001978000000050300048240aa7711902018003000140c080200802008020080200802f2a41750400281
private def o6q0x14 : List Note := unpackNotes 44 582 72 79 579 582 0x18883cd69ad8001950002818048241c8c02b89b5800018000009048352761290017800000600000a060009048153c9d19020180018000503020080200802008020080200a2a882ea0800281
private def o6q0x15 : List Note := unpackNotes 44 582 72 79 579 582 0x188be4d69ad854000a060001848241c938cb89a0ac0000a060000000309048353c8d290000bc0000030000a0600090481945451902008060180080200802008020080200b27282ea0800281
private def o6q0x16 : List Note := unpackNotes 44 582 72 79 579 582 0x198936ed69ad854000a060120900019c9e22b89b5800000a060000000309048354535290017800000030000a0600090481564d919020180018000503020080200802008020080200bf9e82ea0800281
private def o6q0x17 : List Note := unpackNotes 44 582 72 80 579 581 0xc0f026b4da8540005030000601206913b5c4d00000050300006000002403264948000018000000002818004824093f968c820100800140c100804020100804020300018471a82ea1000281
private def o6q0x18 : List Note := unpackNotes 44 582 72 80 579 581 0x2258d69b5000195000140c00240d323eb89a000000a060000002403f8e9480000000000140c00241200018947128c820100800140c100804020100804020300018618682ea1000281
private def o6q0x19 : List Note := unpackNotes 44 582 72 80 579 581 0x3220d69b50a8000a060012069fb55c4d0000005030000001200018470a9480000000000140c002412000189617e8c820100800140c10080402010080402030001876d482ea1000281
private def o6q0x20 : List Note := unpackNotes 44 582 72 81 579 582 0x188fd3b5a6b60001950000a060120907246e6b89a0000cac000028180000090483530bb4a400000032f00000002818002412064ed991902008060180080200802008020080200a74620ba82000281
private def o6q0x21 : List Note := unpackNotes 44 582 72 81 579 582 0x1891b235a6b60001950000a06012090726152b89b580000028180001800009048353b624a4005e00000003000028180024120553a25190201800060000503020080200802008020080200b76aa0ba82000281
private def o6q0x22 : List Note := unpackNotes 44 582 72 82 579 582 0x188c269ad35b0a800028180480003120e476a0b89a0ac0000140c00000480003120d49d0a9480005e00000030000140c0012090326ed2464080201806002008020080200802008028247417504000281
private def o6q0x23 : List Note := unpackNotes 44 582 72 82 579 581 0xed05ad36a150000503000000c481a4e735c4d000000140c000060000024037672520000000c00000000a0600120902504868c82010080005030402010080402010080c000184674a0ba84000281
private def o6q0x24 : List Note := unpackNotes 44 582 72 82 579 582 0x189398dad35b0a800028180480003120e4dd78b89a0ac0000140c00000300024120d5048094800000032f0000000140c0012090328ce546408020180600200802008020080200802a41b417504000281
private def o6q0x25 : List Note := unpackNotes 44 582 72 82 579 581 0x1bab5ad36a0000ca8000281800481a822e5c4d00003000000a060000002404670a520000000c00000000a06001209025482e8c82010080005030402010080402010080c00018585d20ba84000281
private def o6q0x26 : List Note := unpackNotes 44 582 72 82 579 582 0x62821f6b4d6c0001950000503009048394667ae26d60000005030000180000904835520a2520000019780000000050300048240aac2d9190201800030000140c080200802008020080200802cc21417504000281
private def o6q0x27 : List Note := unpackNotes 44 582 72 83 579 582 0x1891980d69ad8540000a0601200006241c94804b89a0ac00000a0600001800009048352c2c9290000bc000000300000a06000904819330791902008060180080200802008020080200a8b6482ea08000281
private def o6q0x28 : List Note := unpackNotes 44 582 72 83 579 581 0x51f9b5a6d40000ca8000140c00240d2c28171340000002818000060000024033069290000000300000000140c00241204a8b5c8c82010080002818201008040201008040600006170b6417508000281
private def o6q0x29 : List Note := unpackNotes 44 582 72 83 579 582 0x1896122d69ad8540000a0600001848241c99810b89b58000000a060000180000904835516ad2900000065e000000000a060009048155c2c91902018000180000503020080200802008020080200b721682ea08000281
private def o6q0x30 : List Note := unpackNotes 44 582 72 83 579 582 0x198997f2d69ad8540000a0600001848241ca8b32b89b5800018000009048355c2b929001780000006000000a060009048156e4211902018000180000503020080200802008020080200ba6bc82ea08000281
private def o6q0x31 : List Note := unpackNotes 44 582 72 84 579 582 0x1989458a6b4d6c2a00c024120e4b84e2e26d6000000140c00000006009048353720894800bc0000001800000140c00120902a74d6d19020180000c0000140c0802008020080200802008029a45905d410000281
private def o6q0x32 : List Note := unpackNotes 44 582 72 84 579 581 0x1708d6b4da85401800481a6e3c97134000060000002403a6ae94800000180000000002818004824094d2248c8201008000140c1008040201008040203000018515ca82ea10000281
private def o6q0x33 : List Note := unpackNotes 44 582 72 84 579 581 0x371c6d69b500001950000140c00240d3a688b89a0000000a060000002404d21c94800000000000140c0024120000189515c28c8201008000140c10080402010080402030000185f15c82ea10000281
private def o6q0x34 : List Note := unpackNotes 44 582 72 84 579 582 0xc4e99b35a6b6000032a00002818048241ca68fc5c4dac000000281800000904835515ba94800000197800000000140c00120902abe2a919020180000c0000140c080200802008020080200802dcf3105d410000281
private def o6q0x35 : List Note := unpackNotes 44 582 72 84 579 582 0x18a68ee6b4d6c000065400005030090483951596b89a0ac00000503000006000024120d57c5325200017800000030000050300048240cb73c946408020180600200802008020080200802f373105d410000281
private def o6q0x36 : List Note := unpackNotes 44 582 72 85 579 582 0x189455e35a6b61500000a0600000612090725f128b89b5800000028180000000030904835373c54a4005e000000003000002818002412054f372519020180000600000503020080200802008020080200a30bc20ba820000281
private def o6q0x37 : List Note := unpackNotes 44 582 72 85 579 582 0x1897c4235a6b61500000a06012090726e764b89a0ac00000281800000900000c48353cdc54a40002f00000003000002818002412065185d51902008060180080200802008020080200a82aaa0ba820000281
private def o6q0x38 : List Note := unpackNotes 44 582 72 85 579 581 0x6e746d69b50a80000503000000189034f36cd71340000000a0600000600000240461714a400000003000000000503000904812a0aa28c82010080000a06080402010080402010180000614ff0105d420000281
private def o6q0x39 : List Note := unpackNotes 44 582 72 85 579 582 0x189e6d1b5a6b61500000a0600000612090728c2beb89b58000000281800001800009048355054e4a400000065e00000000028180024120554fef119020180000600000503020080200802008020080200b411ea0ba820000281
private def o6q0x40 : List Note := unpackNotes 44 582 72 85 579 582 0x18a30a7b5a6b61500000a060120000189072a0a78b89a0ac000002818000018000090483553fb84a40002f00000003000002818002412065a08e91902008060180080200802008020080200b649120ba820000281
private def o6q0x41 : List Note := unpackNotes 44 582 72 85 579 582 0x18a829635a6b61500000a060120000189072a7f4cb89a0ac00000281800000900000c4835682364a40002f0000018002412065b247d1902008060180080200802008020080200baed7a0ba820000281
private def o6q0x42 : List Note := unpackNotes 44 582 72 85 579 582 0x18a9fcb35a6b61500000a0601209072d0446b89b58000000281800000900000c48356c91b4a4005e000000003000002818002412055d76b119020180000600000503020080200802008020080200bd5b7a0ba820000281
private def o6q0x43 : List Note := unpackNotes 44 582 72 86 579 582 0xc4d0428d69ad8540000140c024120e4d9210b89a0ac00000140c000004800003120d4ebb509480005e0000000300000140c0012090327ab6c464080201806002008020080200802008029b19d4175040000281
private def o6q0x44 : List Note := unpackNotes 44 582 72 86 579 582 0x313647cb5a6b61500000503009048393aecaae2682b000000503000001200000c48353d5b425200017800000c0012090329b19a46408020180600200802008020080200802c182a4175040000281
private def o6q0x45 : List Note := unpackNotes 44 582 72 86 579 582 0x313aec335a6b61500000503009048393d5aaae26d60000000503000001200000c48354d8cb252002f000000000c0000050300048240ab0609d19020180000300000140c080200802008020080200802cfc5c4175040000281
private def o6q0x46 : List Note := unpackNotes 44 582 72 86 579 581 0x1ead19ad36a15000005030000000c481a9b1845c4d0000000140c0000060000024060c11a52000000180000000000a060012090259f8b08c820100800005030402010080402010080c0000186b98a20ba840000281
private def o6q0x47 : List Note := unpackNotes 44 582 72 86 579 581 0x1362ead69b5000006540000140c00240d60c082e2680000000a0600000024067e2a252000000000000140c00241200000625ae6208c820100800005030402010080402010080c00001873502a0ba840000281
private def o6q0x48 : List Note := unpackNotes 44 582 72 86 579 581 0x183002d69b50a80000281800481acfc425c4d0000000140c000000480000186b986252000000000000140c00241200000625cd4028c820100800005030402010080402010080c0000187fa85a0ba840000281
private def o6q0x49 : List Note := unpackNotes 44 582 72 87 579 582 0x1899f866d69ad85400000a06012090726b97cae26d6000000028180000090483539a7f529000000065e0000000000a060009048153fd41d190201800001800000503020080200802008020080200a0ff0282ea080000281
private def o6q0x50 : List Note := unpackNotes 44 582 72 87 579 582 0x189ae5d6d69ad80000195000002818048241c9cd3d6b89b5800018000009048353fd40d2900178000000060000000a0600090481541fdf9190201800001800000503020080200802008020080200a6d2b482ea080000281
private def o6q0x51 : List Note := unpackNotes 44 582 72 87 579 582 0x189cd3b8d69ad85400000a06000001848241c9fe9e2b89a0ac000000a060000000003090483541fde9290000bc00000003000000a060009048194da55d1902008060180080200802008020080200aaaba482ea080000281
private def o6q0x52 : List Note := unpackNotes 44 582 72 87 579 582 0x627fa70b5a6b615000002818048241ca0feceb89a0ac000000a06000002400000c48354da54d290000bc00000600090481955573d1902008060180080200802008020080200aecc0882ea080000281
private def o6q0x53 : List Note := unpackNotes 44 582 72 87 579 582 0x6283fac35a6b615000002818048241ca6d280b89b580000000a06000002400000c483555572d2900178000000003000000a060009048155d9805190201800001800000503020080200802008020080200b3374082ea080000281
private def o6q0x54 : List Note := unpackNotes 44 582 72 87 579 582 0x629b498b5a6b615000002818048241caaab70b89a0ac000000a06000002400000c48355d97f5290000bc00000003000000a06000904819666e751902008060180080200802008020080200b4c18c82ea080000281
private def o6q0x55 : List Note := unpackNotes 44 582 72 87 579 582 0x62aaad4b5a6b615000002818048241caecbd4b89b580000000a0600000000030904835666e652900178000000003000000a0600090481569830d190201800001800000503020080200802008020080200b995ec82ea080000281
private def o6q0x56 : List Note := unpackNotes 44 582 72 87 579 581 0xbb2edb5a6d42a00000503000000c0240d666e1d713400000002818000006000002406982fd29000000060000000000140c00241204b995e48c82010080000281820100804020100804060000061e7e094175080000281
private def o6q0x57 : List Note := unpackNotes 44 582 72 87 579 582 0x18b336eed69ad85400000a06012000006241cb4c15ab89a0ac000000a0600000180000904835732bbd290000000032f000000000a0600090481979f8151902008060180080200802008020080200bebd4e82ea080000281
private def o6q0x58 : List Note := unpackNotes 45 582 90 90 584 582 0xbaf960504e5814159418869827500002b4d6c2a000000a0000018000000c24120e43995ba80000e26d6000000005000000c0000006000024120d43cfc028000052002f0000000000c0000005000000c00120902a1f5ea4400001902018000003000000140000030200802008020080200802008902d49000001750400000281
private def o6q0x59 : List Note := unpackNotes 45 582 90 90 579 581 0x452c0a0bcb0282b2801ccace40000ad36a000000ca80000028000006001206879f7bd00001c4d000000001400000300000018000009003ebd40800005200000001800000000000a0000018004824091205a7200000c8201008000005000000c10080402010080402030000006056e2c4800000ba8400000281
private def o6q0x60 : List Note := unpackNotes 45 582 90 90 579 581 0x22960505e5814159400f3ef020000569b5000000654000001400000300090343ebd1a80000e26800000000a0000018000000900481694800005200000000000001400000300090480000018915b8af200000c8201008000005000000c1008040201008040203000000605b80da800000ba8400000281
private def o6q0x61 : List Note := unpackNotes 45 582 90 90 579 581 0x22960505e5814159400faf3f20000569b50a800000280000060012068902ce100001c4d0000000014000003000000120000006056e2b4800005200000000000001400000300090480000018916e034a00000c8201008000005000000c1008040201008040203000000605de142800000ba8400000281
private def o6q0x62 : List Note := unpackNotes 45 582 90 90 579 581 0x452c0a09cb0282b280240b2940000ad36a150000005000000c0024000000c68adc52100001c4d000000001400000300000012000000605b80ca800005200000000000001400000300090480000018917784ea00000c8201008000005000000c10080402010080402030000006062c58c800000ba8400000281
private def o6q0x63 : List Note := unpackNotes 45 582 90 90 579 582 0x5a581413960505650622b713840000ad35b0a80000028000006012090722dc052400007136b00000000280000060000024120d45de13280000520000000197800000000005000000c00120902a3162c2400001902018000003000000140000030200802008020080200802008ead239000001750400000281
private def o6q0x64 : List Note := unpackNotes 45 582 90 90 579 581 0x114b028272c0a0aca00b7010d00002b4da854000001400000300090345de10c80000e26800000000a000001800000090062c57c800005200000001800000000000a0000018004824091d5a45200000c8201008000005000000c1008040201008040203000000607e2876800000ba8400000281
private def o6q0x65 : List Note := unpackNotes 45 582 90 90 579 582 0x5a581417960505650622ef07840000ad35b00000065400000140000030090483918b15620000389b580000000060000024120d475690e80000520000000197800000000005000000c00120902a3f14374000019020180000030000001400000302008020080200802008020091b9fc9000001750400000281
private def o6q0x66 : List Note := unpackNotes 45 582 90 90 579 582 0x5a5814179605056506231629d40000ad35b0a80000028000006000000309048391d5a3aa0000389a0ac000000140000030000001800009048351f8a19a00001480005e0000000030000001400000300048240c91b9fbd00000640802018000001800802008020080200802009223845000001750400000281
private def o6q0x67 : List Note := unpackNotes 45 582 90 90 579 582 0x16960504e58141594188ead19500002b4d6c2a000000a0000018048000003120e47e284280000e2682b00000005000000c0000048000003120d48dcfd68000052000178000000000300048240c9223839000006408020180000018008020080200802008020092fc169000001750400000281
private def o6q0x68 : List Note := unpackNotes 45 582 90 90 579 581 0x452c0a0bcb0282b2803f141240000ad36a150000005000000c00000003120691b9f6500001c4d000000001400000300000000c0000900911c148000052000000000c0000000000a00000180048240925f82b200000c8201008000005000000c100804020100804020300000060a27852800000ba8400000281
private def o6q0x69 : List Note := unpackNotes 45 582 90 90 579 582 0x5a5814139605056506246e7c940000ad35b0a80000028000006012000000c48392446fc20000389a0ac0000001400000300000000c00090483525f829a00001480000000032f0000000001400000300048240c944f0950000064080201800000180080200802008020080200962e2f9000001750400000281
private def o6q0x70 : List Note := unpackNotes 45 582 90 90 579 582 0x16960504e581415941892237a100002b4d6c2a000000a0000018048000003120e497e08280000e26d6000000005000000c0000006000024120d4a278428000052002f0000000000c0000005000000c00120902a58b8bb4000019020180000030000001400000302008020080200802008020097aab79000001750400000281
private def o6q0x71 : List Note := unpackNotes 45 582 90 90 579 582 0x5a581413960505650624bf03140000ad35b0a80000028000006012000000c4839289e07a0000389a0ac000000140000030000012000000c48352c5c5ba00001480005e0000000030000001400000300048240c97aab6d0000064080201800000180080200802008020080200993a0fd000001750400000281
private def o6q0x72 : List Note := unpackNotes 45 582 90 90 579 582 0xb4b028272c0a0aca0c4a277fe800015a6b6150000005000000c024120e4b1714880000e26d6000000005000000c0000000000c24120d4bd55ae8000052002f0000000000c0000005000000c00120902a64e83c400001902018000003000000140000030200802008020080200802009a4f0b5000001750400000281
private def o6q0x73 : List Note := unpackNotes 45 582 90 90 579 581 0x452c0a09cb0282b28058b89540000ad36a150000005000000c00000060120697aab1500001c4d00000000140000030000001800000900c9d070800005200000001800000000000a000001800482409349e14a00000c8201008000005000000c100804020100804020300000060dff8d8800000ba8400000281
private def o6q0x74 : List Note := unpackNotes 45 582 90 90 579 582 0xb4b028272c0a0aca0000006625eaab640000ad35b0a800000280000060000003090483932741320000389b580000000060000024120d4d2784c80000520000000197800000000005000000c00120902a6ffc68400001902018000003000000140000030200802008020080200802009e5f201000001750400000281
private def o6q0x75 : List Note := unpackNotes 45 582 90 90 579 582 0x5a5814139605056506264e81640000ad35b0a8000002800000600000030904839349e0a20000389a0ac0000001400000300000018000090483537fe32200001480005e0000000030000001400000300048240c9e5f1f500000640802018000001800802008020080200802009f9d3f9000001750400000281
private def o6q0x76 : List Note := unpackNotes 45 582 90 90 579 582 0x2d2c0a09cb0282b28000001989a4f01500002b4d6c2a000000a0000018000000c24120e4dff8a480000e26d6000000005000000c0000000000c24120d4f2f8f28000052002f0000000000c0000005000000c00120902a7e74fb40000190201800000300000014000003020080200802008020080200a236add000001750400000281
private def o6q0x77 : List Note := unpackNotes 45 582 90 90 579 582 0x2d2c0a09cb0282b283137fe2120000569ad8540000014000003009048393cbe3320000389a0ac000000140000030000012000000c48353f3a7ba00001480005e0000000030000001400000300048240ca236ad10000064080201800000180080200802008020080200a5af345000001750400000281
private def o6q0x78 : List Note := unpackNotes 45 582 90 90 579 581 0x452c0a09cb0282b280797c5740000ad36a150000005000000c0000000312069f9d39500001c4d0000000014000003000000180000090111b5608000052000000000c0000000000a0000018004824094b5e66a00000c8201008000005000000c1008040201008040203000000613345c8800000ba8400000281
private def o6q0x79 : List Note := unpackNotes 45 582 90 90 579 582 0x5a581413960505650627e74d540000ad35b0a80000028000006012000000c4839446d4f20000389a0ac0000001400000300000000c0009048354b5e65200001480000000032f0000000001400000300048240ca668b810000064080201800000180080200802008020080200aa30c39000001750400000281
private def o6q0x80 : List Note := unpackNotes 45 582 90 90 579 582 0x16960504e5814159418a236a3900002b4d6c2a000000a0000018048000003120e52d797080000e26d6000000005000000c0000006000024120d53345b88000052002f0000000000c0000005000000c00120902aa8c30b40000190201800000300000014000003020080200802008020080200aafaa45000001750400000281
private def o6q0x81 : List Note := unpackNotes 45 582 90 90 579 582 0x5a5814139605056506296bca840000ad35b0a80000028000006012000000c48394cd16520000389a0ac000000140000030000012000000c4835546183a00001480005e0000000030000001400000300048240caafaa390000064080201800000180080200802008020080200ad69481000001750400000281
private def o6q0x82 : List Note := unpackNotes 45 582 90 90 579 581 0x452c0a0bcb0282b28099a2bb40000ad36a150000005000000c000000031206aa30bd500001c4d0000000014000003000000180000090157d5148000052000000000c0000000000a0000018004824095ad28e200000c8201008000005000000c10080402010080402030000006178b678800000ba8400000281
private def o6q0x83 : List Note := unpackNotes 45 582 90 90 579 582 0x16960504e5814159418aa30b9500002b4d6c2a000000a0000018000000c24120e557d4f080000e26d6000000005000000c0000006000024120d56b4a3280000520000000197800000000005000000c00120902abc5b3840000190201800000300000014000003020080200802008020080200b1b1475000001750400000281
private def o6q0x84 : List Note := unpackNotes 44 582 90 90 580 582 0x2d2c0a09cb0282b283155f53420000569ad85400000140000030090000006241cad6941d00001c4d0560000000a0000018000000c000048241aaf16cd100000a40002f0000000018000000a00000180024120658d8a348000032040100c000000c00401004010040100401006755470500000175
private def o6q0x85 : List Note := unpackNotes 44 582 90 90 579 582 0xb4b028272c0a0aca0c56b49ee800015a6b6150000005000000c00000061209072bc5b22400007136b00000000280000060c1d1290307449c00000001848241ab1b145900000a4005e000094db9e82536e760000018002412045aaa37a80000320401305b70a0260b6e0c00000302008025db8d9404bb71b1808020083bee2d01077dc560200b738bc500000175
private def o6q0x86 : List Note := unpackNotes 44 582 90 90 579 581 0x114b0282f2c0a0aca02f16c4d00002b4da8540000014000003000000180481ac6c504400007134000000005000000c2536e7a094db9f800012035546e500000a40182db85060b6e1c0005db8d94176e35f000000c00241203738bb10000064100a092d4d02824b51c0000030402015807fd205601ff381008b42f99021a34a8c09c9c87902681613c0b0e2d7100000175
private def o6q0x87 : List Note := unpackNotes 43 582 90 91 580 581 0x1125814179605056500c6c4f540000ad36a000000654000000a000001800481a9b044420000389a182db87000000005000000c176e36502edc6c600004806e71742000014802092d4d04125a960002c03fe905807fc6000001800b42f99122c1ebaa24340b09e0d469a24000019040f34fdc099e3aea811aaa2c3000000c10d4b847020e69582064e60d0c8908124cc7811a0584f021a6babe04a315c7408a438e9811f3b85100000175
private def o6q0x88 : List Note := unpackNotes 38 582 90 91 580 582 0x2c960505e58141594189aaa330800015a6b6000000654000000a0000018048241cac4586480000e268681613cac1d3347c0000002800000610496a682092d4b00024120c5304b574000029034d757c1462b8e814871d32b16b41af0079a7ee0cf1d7540d55161800000606a5c2380734ac10398343224049331e2a6391fd200000c810d35d5f019450b8f20000019208b5a0d78081e69fb80c9a780891a0c92d0d8f120e985d1350000017d
private def o6q0x89 : List Note := unpackNotes 33 583 90 92 581 582 0x162581417960505528311b9c590800015a35b00000018a8000000a00000182092d4d0910496a584839330c2b280000e236b0d02c278069aeaf81462b90800000617baeca42289baac00f34fdc0cf1d754244feb61e12039a5609293adb32400002903eb9b6a0219da1651b1dd65bf8069aeaf8c8a315c743d239e78a60000018900f34fdc34678ebaa0e194f54b09240e695820231c8fe900000640a42f46b240000031a0834d757c06225717ca000002d5
private def o6q0x90 : List Note := unpackNotes 30 583 90 26 581 582 0xb25814172c0a0aa5000000031446b9e00000568d6c1e9cbe0a834d75680000061462b8e092b3b3821203cd3f66ae91bf280000711a149a9384e4ed6d8c0fae6dc000000c53e9c701d6f1a280d35d5e0a315c701cf3c561203cd3f63afaadca0000029020a4e8980415be510086864fb0b276b6c61a3eb9b681c4e2cba8000006241a6babc1462b8e010e4d69212081e69fb018c31d93400000ce9
private def o6q0x91 : List Note := unpackNotes 30 583 93 28 583 581 0x1bde39127e6c1e9cfad6216c2d7112c0a0aa50079a7ec0e91beb0000015a36a0aa34fb1501a6bab400000060518ae38039e78ac2401e69fb1a43f6dcc00000388d01a193ec04ed6d8c03eb9b700000006c8a7d38e098cee9ebc01a6babc0518ae3801c9ad242401e69fb030348b00000014820293a2602240d54cf024213b5b63020fae6da020272693000000189081a6babc08518ae380813280a424201e69fb0210bb302000000ce9
private def o6q0x92 : List Note := unpackNotes 25 583 64 28 580 582 0x6506def02b13d9d7cd4b0b616b884d84a45250518ae3801888ff6889586b60aa34fb002a07d736e00829f4e3800123a5565f00120a315c7003116d6c211c0d8c0d0c9f60000a4e8980128950261804dc9ad08d5800903eb9b6800c8a7d38e00078cc08df4004828c571c0034606916028064418209c006820293a2600032121aa860234107d736d0001906b0a25001a0c876a483066d
private def o6q0x93 : List Note := unpackNotes 22 583 64 28 581 582 0x1941b7bc0ac4f675f352c241d17a13612914940fae6da005a23fda22561ab81caf1b000a805274500209502610001ad08d5800903eb9b680128b6b6108e068210af34005c055220e0064304b9a4024c510c9ee00240293a260022254098400162e4dec9001207d736d000989594b69092104052744c00040d6144a003410510229066d
private def o6q0x94 : List Note := unpackNotes 19 584 64 27 581 581 0xd7c1c49f589ecebe3588cb0dcf84d84a451283eb9b68002dad824560d881420ca800a80a4e8a0042540984000b937b2400241f5cdb40089d25e2f1c06840dafd8c00102a91070004609734804b213321500090149d1300124a8130800195f89d4800483eb9b680018a77cd221e9d
private def o6q0x95 : List Note := unpackNotes 19 584 64 27 579 70 0x32f83893eb13d9d7c6a5862377584d84a45128a052744c00b4b6b6091583570fd364c0015140aa44140428c12e68000521332150009140a4e8980089d25e2f1c0685dafaf0000b297450004ba4690041bf66e700090154883800304b9a0000f6b37a800480a4e89800277cd221e9d
private def o6q0x96 : List Note := unpackNotes 19 584 64 27 579 69 0xd79bf97f589ecebe3588751d0584d84a4512940a4e8980053a4bc40560d8819a918000a940aa44140451825cd000147b59bd40024a052744c002a3a9d801c068201d3e8000b297450004ba4690041999bc700090154883800304b9a0000a4a6fc800480a4e898001ade9061e9d
private def o6q0x97 : List Note := unpackNotes 17 584 64 27 580 69 0x35bdf820d627b3af8d6231ca60e136129144a50293a2600151d4eb895836213a58e2002a502a9105011460973400051494df9000928149d13000b31465bf8e0441652e8a0009748d20081eb0596001202a9107002432ba3e000680a4e898000dd6a641e9d
private def o6q0x98 : List Note := unpackNotes 15 584 64 27 580 70 0xcb7bf041ac4f675f1a962750fb2136129144a2815488380254753ae2560d4c0fa93e8005450b29743010a25d234400143d60b2c0024502a9107001b31eb4490e05520e43b6004341652e8a00032ba3e000680aa441c000dd6a641e9d
private def o6q0x99 : List Note := unpackNotes 12 584 64 27 580 69 0x196f7e083589ecebe35589d43ec84d84a4512944ba468801d31c1838560d781f527d000ad429a2d980418841fe002caa157440025a25d2344004b5abd523621484d22c9001148b2d95c1ea1
private def o6q0x100 : List Note := unpackNotes 11 584 64 27 580 69 0x32defc106b13d9d7c6ab0b2819b09b0948a25285345b2002a6383070ac1a51397c2a0015019dd3a008200778000391027c98004a429a2d9000972b418c6c6202ad31e1ea1
private def o6q0x101 : List Note := unpackNotes 10 584 64 27 580 69 0xd6cb7add589ecebe35886f73a084d84a45129429a2d900093c5d776560d047de76000a80cee9d0041003bc0000c7cfa7b40024a14d16c8004b940e3e54d1
private def o6q0x102 : List Note := unpackNotes 10 584 64 27 579 69 0x1ac9c428ab13d9d7c6b115c40d909b0948a25285345b2000a8e9c884ac1a01f4fdf0015019dd3a0082007780000bb482a8004829a2d9000316b4a654d1
private def o6q0x103 : List Note := unpackNotes 10 584 64 27 579 69 0x32c9c428ab13d9d7c6ab0e96fe709b0948a252819dd3900228e9c884ac1a0bc8488001501aa48080811ad59c00081dfb1800480cee9c800316b4a654d1
private def o6q0x104 : List Note := unpackNotes 10 584 64 27 579 69 0x1ac38dc22b13d9d7c6b111b231b09b0948a252819dd39000aaaec2b8ac1a025f891001501aa48080811ad59c000690617800480cee9c8002e5017254d1
private def o6q0x105 : List Note := unpackNotes 9 584 64 27 580 69 0x6ab5d215ac4f675f1ac472fb40426c2522894a06774e4002cd3168ca562101aa48080811ad59c00010a124800480cee9c800234378c54d1
private def o6q0x106 : List Note := unpackNotes 9 584 64 27 579 69 0x1556ba42b589ecebe3558b174c584d84a4512940d5240c0116e74a7a56210c1139d808048ceb000023e096000480d5240c00234378c54d1
private def o6q0x107 : List Note := unpackNotes 9 584 64 27 579 69 0x1556ba42b589ecebe3558b174c584d84a4512940919d6000d68d9a1e56210943b6f80815304100004b84ef800480919d60001da873054d1
private def o6q0x108 : List Note := unpackNotes 8 584 64 27 580 69 0x2aad74856b13d9d7c6ab0160b5109b0948a2528943b7080233ac805e15094146b8620005aea2d000484a1db84001da873054d1
private def o6q0x109 : List Note := unpackNotes 8 584 64 27 579 69 0x455ae90ad627b3af8d5602c16a2136129144a50a35c310035ac805e1509407d66da00019f78c8004828d70c4001556c8054d1
private def o6q0x110 : List Note := unpackNotes 6 584 64 27 580 69 0x74c03c7cd627b3af8d4e5017b12136129144a50a35c310015ac805e1509407d66da00687e213454dd
private def o6q0x111 : List Note := unpackNotes 5 584 64 27 580 580 0x34c03c7cd627b3af8d5ca02f62426c252289407d66da004e8802b854291004c3c254dd
private def o6q0x112 : List Note := unpackNotes 4 585 64 27 580 3 0x4300f1f3589ecebe1a8280bd8909b0948a129029febf0029cf02398035105
private def o6q0x113 : List Note := unpackNotes 4 585 64 27 579 67 0x298078f9ac4f675f0d45017b1213612914250415ee4000b96aa88035105
private def o6q0x114 : List Note := unpackNotes 4 585 64 27 579 68 0x498078f9ac4f675f0d44808a8e136129142502122c3000b96aa88035105
private def o6q0x115 : List Note := unpackNotes 4 585 64 27 579 68 0x498078f9ac4f675f0d43cf0136136129142500b3f92800b96aa88035105
private def o6q0x116 : List Note := unpackNotes 4 585 64 27 579 67 0x298078f9ac4f675f0d43cf01361361291425082a38b00095f1e10035105
private def o6q0x117 : List Note := unpackNotes 4 585 64 27 579 68 0x498078f9ac4f675f0d42b8577a136129142503cf91c00095f1e10035105
private def o6q0x118 : List Note := unpackNotes 4 585 64 27 579 68 0x498078f9ac4f675f0d40f9774e1361291425032beee80095f1e10035105
private def o6q0x119 : List Note := unpackNotes 4 585 64 27 579 68 0x68e6dc37ac4f675f0d435fea561361291425032beee80095f1e10035105
private def o6q0x120 : List Note := unpackNotes 4 585 64 26 579 67 0x29cdb86f589ecebe1a8d7fa9584d84a450943c664a8006b0f000035105
private def o6q0x121 : List Note := unpackNotes 4 585 64 26 579 68 0x49cdb86f589ecebe1a87fa33604d84a450946f689b4006b0f000035105
private def o6q0x122 : List Note := unpackNotes 4 585 64 26 579 68 0x685b52d1589ecebe1a8398f9884d84a450946f689b4006b0f000035105
private def o6q0x123 : List Note := unpackNotes 4 585 64 26 579 67 0x285b52d1589ecebe1a8398f9884d84a450944bcdb7c0059418e4035105
private def o6q0x124 : List Note := unpackNotes 4 585 64 25 579 67 0x28b6a5a2b13d9d7c350e63e6213612914252d66a780005f40ac035105
private def o6q0x125 : List Note := unpackNotes 4 585 64 90 579 68 0x34589ecebe1a8ce720384d84a45094b59a9e4000be815a035105
private def o6q0x126 : List Note := unpackNotes 3 585 64 25 580 68 0x3659ce406c39dc590592d66a780005f40ac035105
private def o6q0x127 : List Note := unpackNotes 3 585 64 25 579 68 0x491d8a1ac39dc59059257108c0005f40ac035105
private def o6q0x128 : List Note := unpackNotes 3 585 64 24 579 68 0x9062604b0e77164164a90f420005f40ac035105
private def o6q0x129 : List Note := unpackNotes 3 585 64 23 579 68 0x12b0aa80c39dc590592236fc0005f40ac035105
private def o6q0x130 : List Note := unpackNotes 2 8 64 24 580 68 0x266730ce1873b8b20b82fa05601a882
private def o6q0x131 : List Note := unpackNotes 1 8 28 24 3 579 0x4cc638ec33b1f0b0
def plan6q0 : List Round := [(10,o6q0x0),(61,o6q0x1),(119,o6q0x2),(348,o6q0x3),(543,o6q0x4),(1166,o6q0x5),(2947,o6q0x6),(3848,o6q0x7),(7809,o6q0x8),(11774,o6q0x9),(14245,o6q0x10),(20332,o6q0x11),(32877,o6q0x12),(50489,o6q0x13),(57691,o6q0x14),(83963,o6q0x15),(105882,o6q0x16),(118326,o6q0x17),(162292,o6q0x18),(197743,o6q0x19),(261426,o6q0x20),(368872,o6q0x21),(433585,o6q0x22),(468962,o6q0x23),(546165,o6q0x24),(588159,o6q0x25),(679364,o6q0x26),(1083936,o6q0x27),(1227083,o6q0x28),(1467814,o6q0x29),(1555421,o6q0x30),(2053685,o6q0x31),(2166190,o6q0x32),(2531555,o6q0x33),(2941299,o6q0x34),(3240818,o6q0x35),(3732271,o6q0x36),(4277607,o6q0x37),(4472013,o6q0x38),(5545264,o6q0x39),(5781200,o6q0x40),(6275577,o6q0x41),(6534330,o6q0x42),(8258831,o6q0x43),(10304056,o6q0x44),(11063491,o6q0x45),(11458577,o6q0x46),(12280398,o6q0x47),(13595036,o6q0x48),(14055844,o6q0x49),(16538025,o6q0x50),(18176960,o6q0x51),(19934794,o6q0x52),(21817143,o6q0x53),(22473252,o6q0x54),(24530581,o6q0x55),(25978498,o6q0x56),(26726033,o6q0x57),(30708545,o6q0x58),(37011975,o6q0x59),(38978966,o6q0x60),(39991354,o6q0x61),(42075163,o6q0x62),(50015053,o6q0x63),(53741324,o6q0x64),(60409697,o6q0x65),(61814515,o6q0x66),(64697512,o6q0x67),(69209634,o6q0x68),(75588028,o6q0x69),(80653661,o6q0x70),(85969737,o6q0x71),(89656928,o6q0x72),(95408521,o6q0x73),(103502487,o6q0x74),(107737340,o6q0x75),(116595554,o6q0x76),(128423603,o6q0x77),(130893217,o6q0x78),(143779788,o6q0x79),(146467188,o6q0x80),(154755766,o6q0x81),(160473625,o6q0x82),(169345680,o6q0x83),(181741270,o6q0x84),(188188231,o6q0x85),(191475284,o6q0x86),(198178383,o6q0x87),(219346552,o6q0x88),(234371394,o6q0x89),(242166869,o6q0x90),(258339575,o6q0x91),(266723142,o6q0x92),(279679019,o6q0x93),(307000902,o6q0x94),(311742141,o6q0x95),(356925699,o6q0x96),(373025107,o6q0x97),(401060175,o6q0x98),(418622279,o6q0x99),(436754938,o6q0x100),(442928057,o6q0x101),(461840496,o6q0x102),(494699149,o6q0x103),(515237580,o6q0x104),(536408990,o6q0x105),(543609010,o6q0x106),(565644440,o6q0x107),(588343089,o6q0x108),(603850478,o6q0x109),(611718133,o6q0x110),(660550758,o6q0x111),(703429984,o6q0x112),(712250315,o6q0x113),(730139562,o6q0x114),(757602647,o6q0x115),(785833279,o6q0x116),(795416501,o6q0x117),(854769496,o6q0x118),(875272801,o6q0x119),(906716613,o6q0x120),(949950439,o6q0x121),(1006145595,o6q0x122),(1052867449,o6q0x123),(1113536148,o6q0x124),(1163928766,o6q0x125),(1202831123,o6q0x126),(1242700611,o6q0x127),(1269825410,o6q0x128),(1325404700,o6q0x129),(1368271485,o6q0x130),(1397421386,o6q0x131)]
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
private def o71q0x0 : List Note := unpackNotes 2 71 0 2 2 2 0x92e94
private def o71q0x1 : List Note := unpackNotes 15 582 69 68 68 68 0x95d5d01c1c865000000000001e9752a81
private def o71q0x2 : List Note := unpackNotes 28 582 70 70 582 70 0xd05b9651410c141028205040a0817b02fa286141028205045e081411aee1b2000143000000001830500108ba8281
private def o71q0x3 : List Note := unpackNotes 40 582 71 71 583 582 0x1681c7b59010022f021bc18e214180400801002004008011ceb26a4005e000000a0c0000005444c8100c0c028302008020080200802008020089d2175
private def o71q0x4 : List Note := unpackNotes 44 583 72 72 584 582 0xb4067ea468040045e0200200200213e06284140c010010010011ccdabb8800bc06000503000000000e4290017800030002818000000888ac8a910401090482008cd282c9
private def o71q0x5 : List Note := unpackNotes 44 583 73 73 584 582 0x2901afd9588040040045e0200200200200200215e1620180239ab49ab40002f00000180140600000e4473880005e001406000000c0000a909244a84009048033f90ced
private def o71q0x6 : List Note := unpackNotes 44 584 74 75 584 582 0x1480b83e34855e16200c0117808008008008008008008008008e6aca9ad2000178000000000030390832b40002f0000000500c00000e848031c42405928032501a2b5843d9d
private def o71q0x7 : List Note := unpackNotes 44 584 75 76 584 579 0x525e509080400400c008008578588028030040040040040040042acdedc880002803000000000000060013f2d2000000000000000500600240fc5684804a0064a00acca8a9d1
private def o71q0x8 : List Note := unpackNotes 44 585 76 77 584 582 0xa4052b72ca11008008008bc042bc2c4006008008008008008008e6ac91694a0000301780000280180000000e436739100002801817800600000000003a1a0fb1690680b09012034b64a229b1d
private def o71q0x9 : List Note := unpackNotes 44 585 76 77 584 582 0x290170ff128d4020020022f010010010010010af0b100180200239ab4a7cb480005e00000600000003911ed2940002f00000500300001800000a8e8c7ce343a0048090077e2256b41
private def o71q0x10 : List Note := unpackNotes 44 585 77 78 584 582 0x2daf446e2422958800a0030045e0200200200200200200200200200239ab384dc52002f000000000018000a003001c893f4b4800bc0000005001800000000c03a10cc94a2c94003128012024915b294c836d
private def o71q0x11 : List Note := unpackNotes 44 585 77 79 584 579 0x4c35e1c452010010af0b1000a0030040040040040040040040042ac887c49400050018000000000000c00000dff7148000000000000005001800060011ee9690940031280120242b01d55c3a1
private def o71q0x12 : List Note := unpackNotes 44 585 78 79 584 579 0xa77f9e1452010010af0b1000a001802002002002002002002002156617d8750000000280060000000018000021f68928000a0018000000000000003000db738a4250006128001400302404856f4aa88bd5
private def o71q0x13 : List Note := unpackNotes 44 586 78 80 584 582 0xb404f29fcb1074020022faf0003162000a00180200200200200200200200239ab27739e24005e00002800600000000000019c8611d8750000602f00001400300000000003210b74494090005000c092c04a0006094d158d2189a609
private def o71q0x14 : List Note := unpackNotes 44 586 79 80 584 582 0xb405153e2ac82201001178080080085780018b100050006008008008008008e6acf26de5a8000019780000a000c0000000001c89d7d3c4800bc0000300000000003a1a300e61d40d2c012000a000c090125b82aace2655
private def o71q0x15 : List Note := unpackNotes 44 586 79 81 584 582 0x29013271e4e90d4020020022f010010010010010af0b10003004004735645438aba0001780000018000140018000001c87916f2d40002f0001400180000000300000151d138ba78507400900900761ba32fe679
private def o71q0x16 : List Note := unpackNotes 44 586 79 81 584 582 0x2daf3f9fff450a56200050006008bc04004004004004004004004004004735664d7c9da002f000000000003000028003001c88a671574005e000000002800300000000601d0f10de5a8b2500030940090092456cb23cdf6a5
private def o71q0x17 : List Note := unpackNotes 44 586 80 81 584 579 0x28e338e390a40200215e162000500030040040040040040040040042acfe66fe920000a00060000000000000c00001930d93b4000000000000000a000600006002275a2ae84a00030940090090aedc66c0b6d9
private def o71q0x18 : List Note := unpackNotes 44 586 80 82 584 579 0x26185e188852010010af0b100014000c010010010010010010010010ab2389e38f4000000014000c0000000006000007f1f7f490000280018000000000000000600191ed93b4250000c12800028001812012158d347d6170d
private def o71q0x19 : List Note := unpackNotes 44 586 81 82 584 579 0x13b69ddb5a148040042bc2c400050001802002002002002002002002156617fb0c5400000001400060000000003000004709a38f40000000140006000000000000c003f6b9fd24250000c2500240242b5ecad69b741
private def o71q0x20 : List Note := unpackNotes 44 586 81 82 584 582 0x1480a745f3a390640200215e2fb10000c010010010010010010010011cd59db36edb10000bc00028000c0000000001c8c2eb618a800000602f0000a00030000000000322373d1c7a0024024b0000a0003226bbc42f66c795
private def o71q0x21 : List Note := unpackNotes 44 586 82 83 584 582 0x5a026ed4dbb5d034020022f010010010010af000062c4000280006008008008008e6ac9d11a747a002f0000300000a00018000000000390ed873b6c4005e0000050000c00003000000000222230a9cc3150440000a0001812012014ca5a999fa7bd
private def o71q0x22 : List Note := unpackNotes 44 586 82 83 584 582 0xa405048dc1242188040040045e0200200200200200215e1620000c011cd59bb476ed840002f00000000600001400030000072274269d1e80005e0000a00018000000000600005484769f9db5a10801201200cdebbdcabe7e1
private def o71q0x23 : List Note := unpackNotes 44 587 83 83 584 579 0x1467468cea418abc2c400028000300400400400400400400400400400018010ab4121682494000000000000c00000000500006006ecdcddb08000000000000140001800006000010939cb274720840090048033cc6e60c52c15
private def o71q0x24 : List Note := unpackNotes 44 587 83 84 584 582 0x29012906b520ea0855e16200006008bc0400400400400400400400400473564672e8ceb4000001400018178000000000000180e4411f6824940002f000000000000050000603a12375e66ed840480b250000304a0345621fd6a96ec45
private def o71q0x25 : List Note := unpackNotes 44 587 83 84 584 579 0x4b0b8d617682100800800018010010af0b100005000060080080080080080085594831a9079000000500006000000000000000c00467068ceb4000001400018000000000000049045ba092501201280001825005663e17871cc79
private def o71q0x26 : List Note := unpackNotes 44 587 84 84 584 582 0x5a02661066611a054020022f010010af000031620000a00006008008008008008008e6acb0b5cb0bc40000180bc0000000140000c0000000722904f290790000005000035e00003000000000000c849199f919d68090000140000c58480240698d5b76c8baccc9
private def o71q0x27 : List Note := unpackNotes 44 587 84 84 584 582 0x5202a2d8ea2da2008008008bc040040040042bc2c400006008008008e6accc1dccc2440002f000000c0000140000c0000000722c2c72c2f10000bc0000002800018000030000000a8c948039483a8190024012010ecd0ada580ced
private def o71q0x28 : List Note := unpackNotes 44 587 84 85 584 579 0x25c2d35c2dd004004004004004004004004004000060040042bc0516b7516d10000000000300000000050000300000660ce6612200000000000500003000003000000019161419617881900000a000060480240218663eeedbad21
private def o71q0x29 : List Note := unpackNotes 44 587 85 85 584 582 0x5a026e42b3721882d008008bc040040040040040040040040042bc00006722e161970b74005e00000000000c00000e4516a728b68800bc0000000000014000060000060008928cc07c6611a094009004802b4edc584f30d49
private def o71q0x30 : List Note := unpackNotes 44 587 85 85 584 582 0xb404e9aee74d81042010af0000197d880001400006008008008008008008008008008e6acdc83e6e43500178000000000000006039170accb85ba002f00000000000032125166328b688090164a0000182501a2b90ab99e776d7d
private def o71q0x31 : List Note := unpackNotes 45 587 85 85 584 582 0x5a029a4574d230815008008bc040042bc000062c40000a00003004004004004004004735674d6b3a6c280000180bc0000500001800000000001c8dc8166e43500178000060000000000019092e137970b740480b0900480d0dcb2d0806824a432a9c72dcdc1
private def o71q0x32 : List Note := unpackNotes 45 587 85 85 584 579 0x1515c7a8ae640a804004004004004000060040042cc2d40000a000030040040042bd348969a4650000030000000000280000c0000000074d5b3a6c2800000003000000000000126e3c73721a8090024012006e596840345289b65f544adf5
private def o71q0x33 : List Note := unpackNotes 45 587 86 85 584 579 0x2be2b32f8af40a804004004004004000060040042cc2d40000a0000180200200215ea2b8328ae7400000c0000000000000140000300001348764d2328000000060000000140000300000000093a68b8e9b0a0240090000280000602400dcb2d08068a5b33db2c664e29
private def o71q0x34 : List Note := unpackNotes 46 587 86 86 584 582 0x2d01373cbcdcf390120100117808008008008008598000062d40000500000c010010011cd797c54e5f160800bc000000c0000000000500000c000391456e6515ce800bc00000000300000000500000c0001115268fdc9a46502a00480000a00001809012a257d40c24f30530090ea8374b66d24e51
private def o71q0x35 : List Note := unpackNotes 46 587 86 86 584 582 0xa404f372f3cdcd4168040040045e0200200200200200200216e17200000dcd99b9e466e79e80005e0000000000c00000500000c0003917c52e5f16080005e00000000000a00001800000c00253cd592515ce81279829804a632cb2d180c800002800006048024068ee6283bb3f54e81
private def o71q0x36 : List Note := unpackNotes 46 587 87 86 584 582 0x2d0146177c8c2f48210085b8000065f7200002800003004004004004004004004004004736679b918f373900178000000000000003000001400001b91b9e26373cf4005e0000000000005000006000108497c4a62f8b0404813512bea024f30530090cb2cb3e00000c0c80d1de9b9b605520eb5
private def o71q0x37 : List Note := unpackNotes 46 587 87 86 584 582 0xa40541553282aba044020020022f010b70b900000300400400400400400473668c2e99185ed0000000c000005000006bc0000000000391e6e1e3cdce40002f0000060000000000000050000069434dcecf1b9e7a034098480240512bea024f304f000006024d29a4eda66467eef5
private def o71q0x38 : List Note := unpackNotes 47 587 87 87 584 581 0x4a7f7d94ff05022010010010010010010000060040042dc2e4000028000030040042cca0aa3941561000000060000000002800003000000001185c3230bda00000000a00000c00000300000000003a12e1e36479b9c809ba3d7d18004802402895f50123cc14c02452c1ace6d2e18f29
private def o71q0x39 : List Note := unpackNotes 47 587 87 87 584 582 0xb404d04799a08fd0040045e0200200200200200217600000c5e800005000006008008e6dca7f7794ff09001780000000600000000001400001800e45054dca0ab0800bc000000002800003000000c000000222ad8a8a48c2f481523d7d18004802402895f50123cc14c02442ecf3f74c9b4f51
private def o71q0x40 : List Note := unpackNotes 47 587 87 87 584 582 0x52026c921cd9246829008008008bc040040040040040040040042ec723411ce6823f40002f0000000000018000005000006003914fedf29fe12000178000000000000a00000c0000030128a0a779415610a257d4048f30530095c557250280000302a47afa30009004a243790517d8ca8f85
private def o71q0x41 : List Note := unpackNotes 48 587 88 87 584 582 0x29013aed763aed8a064020021762fbd00000180200200200200200200200239b73648f63649220001780000000000723411a63411fa0000000c05e00000000000028000018009453fa6c53fc240258ac2740d8ac26c5c0512bea02479829804855725028000018154484ff984c79756fb9
private def o71q0x42 : List Note := unpackNotes 50 587 88 87 584 582 0x2d013d5b763d5b8a034020022f010010010010bf0000063040000280000180200200200239bb3aed5e3aed92002f000003000000a0000060000000000e46c919c6c9244005e000000018000000002d0d5b4e2a3411fa035b47afa30062b09d0c5613600512bea1a8b65e20ea9c67e0000062549441404a42cd62d216d8ff1
private def o71q0x43 : List Note := unpackNotes 50 588 88 87 584 582 0xa4053633993633c8188040040045e0200200200200200218e19200000300473867ab6bc7ab7240002f0000000006000001400000c00001c8ebb4f8ebb6480005e00000a000006000000000018000315324c51b24911538d0c2928829188a4070300891ebe8c018ac27431584d80144afa8896d578f9be36a9821
private def o71q0x44 : List Note := unpackNotes 50 588 88 88 584 582 0x29013060a73060b102163864800000c0117808008008008008008008008008e70c9b199c9b19f40002f00000000000000181c87ab67c7ab7240002f00000000002800001800002d229d208ebb64862b09b00144afa91916cbd400000c2a71a1829288281124070300888f5f460152d934b0dd95b39855
private def o71q0x45 : List Note := unpackNotes 50 588 88 87 584 582 0x1680b3f16f33f179015008008bc0400431c000018c900000a000006008008008008008008e70d8304d98305a8000006000001400000d78000000000003926c65326c67d0017800001800000000000000a00000605a5204923d5b9223d7d1808d8ac27431584d80144afa845b2f10a9c67e000006292882889cbe0f19f6d1fd895
private def o71q0x46 : List Note := unpackNotes 51 588 89 87 584 579 0xb5cc4b1ae62a80a804004004004004000018010010c70c900000a00000300400400430d9f8b18cfc5f400000300000000000a0000030000000030608b18305a80000005000001800000600000000000041d32a26c67d11ebe8c018ac27431584d80144afa845b2f10a9c686149441404c571f90000018049311f776b157fc18c1
private def o71q0x47 : List Note := unpackNotes 51 588 89 87 584 579 0xb9a80f1cd40c80a804004004004004000018010010cb0cd00000a00000300400400431dae61f8d731640000030000000000000014000006000033f15319f8be8000000018000000014000006000000002e9eba3060b511ebe8c000002800000c62b09d0c5613600512bea116cbc42a71a1852510501315c7d401235453aab3c46398f5
private def o71q0x48 : List Note := unpackNotes 51 588 89 87 584 579 0x2ff509c7fa86202a0100100100100100000600400432c33400002800000c010010010c773500639a81d000000c00000000000000500000180000d730bc6b98b2000000006000000000000a000003000009df4a8cfc5f447afa30062b09d0c5613600512bf2000003116cbc42a71a1852510501315c7d4012356421ab6ca6e9929
private def o71q0x49 : List Note := unpackNotes 52 588 89 88 584 582 0x5a0283fc0641fe0d009008008bc0400400400400432c00000c66800002800000c010010011ce39fea0d8ff50d4005e0000001800000000002800000c000391cd3f98e6a074005e0000000006000000002800000c0003d59728c8d7316418de219c9c25a5e3dc01223d7d18018ac27418ac26c00512bf200000308b65e20a9c6860a4a20a12630b1ebba09861959
private def o71q0x50 : List Note := unpackNotes 52 588 89 88 584 582 0xb40536959c9b4ada0620100117808008008008008008008008678000018d1000005000001b9cb41fdf720ff08800bc00000000006000000050000018000723fd40b1fea1a800bc000000000000060001a8d284e473503a1538d0c1494414acf9f4ba06f10ce025a5e3dc01223d7d18018ac28400000618ac26c00512bea226bc11253d664b598d
private def o71q0x51 : List Note := unpackNotes 52 588 90 89 584 582 0x52025557471555d440859e1a2000000c0117808008008008008008008008008e72c9b4ab626d2b880005e00000000000000300000028000006e441fde7107f8440002f000000000000a00000180006a116e6a87fa86a0c5613600144afa9588b65e2054e343029288281f3e97406f10ce024d2f1e6000001804847afa300a9ac933956100ccd9c1
private def o71q0x52 : List Note := unpackNotes 52 588 90 88 584 582 0x5202bb301e2ecc0c8088040040045e0219e1a2000000c010010010010010011ce5aaab9d8aaaeaa00000000c0bc00000000003926d2a389b4ae200017800000c0000000000000028000006e42416c80441fe1100911ebe8c05662b09d062b09b00144afa822d97882a719f800000614944141f3e9740de219c44d645a6864fe0fd9f5
private def o71q0x53 : List Note := unpackNotes 54 588 90 89 584 582 0xb404ccdcfe3337448020022f010010010010010010cf0000018d10000028000006008008e72cbb30062ecc0e800bc00000000c000000a00000180000000e455572b1555d540000000a000001af00000000000c0000006a0f08d289b4ae20f9f4ba037886704a5146979fc3706047afa30018ac2740c5613600144afa8116cbc40a9c67e00000191159b9e32883fc2203209085982c64fe0f9a11
private def o71q0x54 : List Note := unpackNotes 55 588 90 89 584 582 0xa404d3062e34c18e8148040040045e020020020020020020020021ae39199b9cc666e890000bc00000000000180000014000003001c8bb2fe62ecc0e80005e00000000a00000180000000000180e45556e31555d540a257d408b65ea00000182a71a1978a4a20a07cfa5d01bc43382528a341fc3706047afa30018ac2740c561362a5344faa513695c40a414cb7280888513b8691df05a31
private def o71q0x55 : List Note := unpackNotes 55 588 90 89 584 582 0x16809ccaf5c732be101d008008bf6c00000637400000a00000180200200200200200200200239d734c1858d30642002f0000000000000000067233372d8ccdd12000000602f000000000000002800000600391765ebc5d981d062b09d031584d97802895f5022d97881538cfc000003052510503e7d2e80de219c129451a0fe1b83023d7d18aacdbf522aabaa833114cb71800000606248698db0d6df8475a5d
private def o71q0x56 : List Note := unpackNotes 59 588 90 89 584 580 0x13cfc0f8f3f05203a010010010000018010010db0dd00000280000060080080080080086b9ccaf3c732be50000000000a0000018000000000000003034c1798d306420000006000000000000000ccdc36333744831584e818ac26c002895f5022d97881538d0c0a4a20a07cfa5d01bc43382528a440000030fe1b83023d7d1857a7b845d981d48495c0aa4012209f0fb8232093e63000000c06442423102a00931d4050c06a20343734dbc5a91
private def o71q0x57 : List Note := unpackNotes 60 588 90 88 584 582 0x1480bebd4d8faf54a01a010010011780800875876800000300400400400400473cef3f0263cfc16800000000cbc0000000014000003000000393995dd8e657ca0001780000140000030000006000000000e48f4bd234c190894a28d0fe1b83047afa32f018ac27418ac26c00512bea08b65e20a9c6860a4a20a0f9f4ba42a6f9bd199ba24091188150048ea0286262996e5012ae055200904f87dc4454b92814000003015047433b8079273ddac5
private def o71q0x58 : List Note := unpackNotes 60 588 90 89 584 582 0x2d014816a39205a9a06a010011780800800800800800800877800000c78800001400000300473d67d7a8f1f5eaa4005e000000000300000028000006000000723cfc018f3f05a002f00000000001400000300000030000039167174c732be5052510503e7d2e9786f10ce094a291000000c3f86e0c08f5f460031584e818ac26c002895f5022d9789486d5756a469832100d5c3788670121188150048750143014cb728092b8154802409f0fb8494993db37f8e261b01
private def o71q0x59 : List Note := unpackNotes 61 588 91 89 584 579 0x1deadc58715b8b1a06af100000280000030040040040040040040040040040000060040043ad205a6e240b54400000000000060000000000050000006007d7a7f0faf552000000000000028000003000000300000030490d879f82d052510503e7d2e80de219c129451a0fe1b83023d7d180000014000001831584e818ac26c002895f5022d97880da616728732be500d06f10ce024231032000000c0243a80a180a65b940495c0aa401204f87dc11f93c21250cb7acc626581b31
private def o71q0x60 : List Note := unpackNotes 64 588 91 90 584 582 0x1e65b80d98b701b90357a800000a000000c01001001001001001001001001000000c0080087795b8aee2b71644000000a000000c000000000006000000001205a4e240b544000000000000000c0000000014000001800c8292e1f5eaa40a4a20a03e7d2e806f10ce04a514681fc3706023d7d18000000a000000c0c5613a031584d8002895f50116cbc49426027ad50f3f05a012f8bd1a3700de219c745aeb268b8a44e3701d4050c02996e900000064486829c858b6028f004f87dc08fc9e10522ea298cd59161b65
private def o71q0x61 : List Note := unpackNotes 66 588 91 90 585 582 0x1fe5de1418bbc28903540400000500000060040020010008004002001000800400000300100083ecb701a316e037a00000050000006000000000003000000000adc56715b8b220000005000000600000000000000c00000076c73f1205aa2052510501f3e974037886702528a340fe1b83011ebe8c0031584e80c56136000a257e40000018116cbc4c50f878687d7aa9560805acc0bd1a3700de219c0b5d64d029138dc075014300a65ba4000001843414e40b6028f004f87dc08fc9e101f3e9740462110a9ad4f8989b95
private def o71q0x62 : List Note := unpackNotes 68 588 91 90 585 579 0x8398b162e3162c740d509000001400000180100080040020010008004002001000000c0040021032ef09cc5de14680000014000001800000000000c000000002dc064c5b80de800000140000018000000000000030000002517dfc56e2c88149442400000181f3e974037886702528a340fe1b83011ebe8c0031584e80c56136000a257d4045b2f1083171944816a880805acc0bd1a3700de219c0b5d64d029138dc075014300a65b9410d053902d80a3c013e1f7023f279400000181f3e97403463fcd50faf55201a41bc43384521ed8a0d4f8985bb9
private def o71q0x63 : List Note := unpackNotes 71 588 91 89 585 582 0xb61eead23b1d5a48205288800001400000180117804002001000800400200100080040023985b162c2c62c5908000002800000302f000000000000030000725de1318bbc28d0000005000000605e000000000000000180e4b7014b16e037a0512bf2000000c116cbc4bc54e343029288281f3e97406f10ce094a28d07f0dc1811ebe8c0062b09d031584d9caa3243a2b7164423f279400000183e7d2e97802929e02016b305e8d1b80de219c16bac9a0a44e3703a80a180a65b9421a0a720b6028f1906eb696844816a88068e0d31bc9780341bc43380690c82c401a08532dca02151f28a4dcd0429bd1
private def o71q0x64 : List Note := unpackNotes 75 588 91 89 585 581 0x5f8a1d63f143c40a401000846c23a00000500000060040020010008004002001000845dd5a45e3ab49140000014000001800000000000000300000c58af718b1642000000a000000c000000000000000006005de10d8bbc28d02895f9000000608b65e2054e343029288281f3e97406f10ce094a28d07f0dc1811ebe8c0062b09d031584d852157c45b80de847e4f2800000307cfa5d000a4a780805acc17a346e037886705aeb26829138dc0ea028602996e5086829c82d80a3c037201aca2b71634036a2a5b8081013a824797a346e03788671a5aeb26810092ea438ea028602996e5021553a74e5d3179c05
private def o71q0x65 : List Note := unpackNotes 78 588 91 89 585 582 0xb4031b9fc72373fa203a0080045f2b0000018968000014000001801000800400200100080040023993bf1437c7e287a800bc0000002800000300000000000000067275690b8ead2450000000605e000000000000e4c58ab318b16420c56142000000c18ac26cbc0144afa8116cbc40a9c686052510503e7d2e80de219c129451a0fe1b83023d7d19ca00e8e22ef0a3443414f400000185b014797827c3ee08fc9e103e7d2e8005253c0402d660bd1a3701bc43382d759341489c6e07501433176483045b80de80970f20680000030090413e1f7010805acc8c7fa15b02a5b808013a82417a346e037886705aeb2680092ea40ea02861229a0f308f0af705c31
private def o71q0x66 : List Note := unpackNotes 81 588 91 89 585 582 0x20010008bc0200109b84e4000000c0080040020010008e6671b9fbb2373faa00000000197800000a000000c0000000001c9f8a1963f143d40002f00000140000018000001800000000390e6a4ec75692284a514880000030fe1b83023d7d1978062b09d031584d800512bea045b2f102a71a1814944140f9f4ba7223ee928c58b210b5d65100000061489c6e07501432f0a65b9421a0a720b6028f009f0fb823f27840f9f4ba001494f0100b5982f468dcd4cca6c5177851a16baca2000000c0092ea40ea02865614cb7298a381292561d129f804f87dc0402d6607fa15b02a5b808013a82417a346e2abc00ba8b701bd022105cc238000003025041a4320b100682049588f0af705c31
private def o71q0x67 : List Note := unpackNotes 83 588 91 89 585 582 0x100080045e010008004002001000824020000006012008e68722383724470a200017800000000018000001ca373f5646e7f540002f00000140000018000000000018000392381e7c7e287a82a71a1814944140f9f4ba5e1bc4318000003094a28d07f0dc1811ebe8c0062b09d031584d800512bea72fc59d88ead245001494b00000060402d660bd1a372f0de219c16bac9a0a44e3703a80a180a65b9421a0a720b6028f009f0fb823f2784e4fc5fe918b16420a96e0a000000c013a82417a346e5e1bc43382d7593400497520750143014cb72847025240744a7e013e1f70100b598c9091ba22ef0a3448a96e0a000000c1824232c9e0091c3788670d2d75934043a41cd3b00e821122b50efc1f8bdc65
private def o71q0x68 : List Note := unpackNotes 85 588 92 90 585 581 0x20010008004002001000800400000300480214b4bf055c4bf05c40000000000000180024000002800000180480488e09c488e14400000000000002800000180000000600000ad567f11b9fd502a71a180a4a20a06043f2807346aa000000602016b303f86e0c047afa3000c5613a031584d8002895f508eb3bd43f143d40a9c6860100b59817a346e01bc431800000182d759340a44e3701d4050c02996e5043414e40b6028f004f87dc08fc9e1035c63143ab49140a96e0a0000006004ea0902f468dc037886702d759340024ba901d4050c02996e50470252403a253f004f87dc02016b301eb14f43162c840a96e0a0000006a8ab83e91e2f468dc037886702d759344824182bc50048414cb72810402d6604064f0683048e02e76009074ce983d87dbb45c99
private def o71q0x69 : List Note := unpackNotes 83 588 92 90 585 582 0x6c0200a802001048040090047353513c24c513c2a403415800000009000000600906a4bf051c4bf05c40002f0000000120000014000000c0241c8bf87471223851031584d8002895f52f08b65e202a71a180a4a20a0bca9dc800000181fca1fc02016b303f86e0c047afa301c9ad9c6111b9fd505b01478027c3ee047e4f0978d09455000000302a71a180402d6605e8d1b806f10ce05aeb2681489c6e03a80a180532dca72a190fb43f143d40744a7e009f0fb80402d665e1fe855c000000c0a96e020027504817a346e01bc433816bac9a00125d480ea0286014cb729a9e684010ead2450064f08800000189101168a063c289fc9c3fd0ad80a96e02055c1f4817a346e01bc433816bac9a32234b4244c3a80a180532dca223693f943162c84080c9e110000003020d1247adc01a08744a910187dbb45cb9
private def o71q0x70 : List Note := unpackNotes 78 588 92 89 585 582 0x5804000000604a008c69762e2eb162e30100d6c00a80048009072a2783f8a27854806d6000001800000001200241a9d022be25f82e208f5f4602f18ac2740c5613600144afa8116cbc40a9c6860525105093e8ace4000000c024100b599c8c0c43624470a20ea028602996e52f43414e416c051e013e1f7047e4f083425154000000c1538d0c0402d660bd1a3701bc43382d75934e4a69d8d11b9fd50750143014cb7297a38129203a253b0000003013e1f70100b5981fe856c0a96e02004ea0905e8d1b80de219c16bac9a72fbb3d687e287a83a80a180a65b94bc2016b30064f08800000184045a283c289fc0ff42b6054b701055c1f482f468dc06f10ce0b5d64d1d06ea7d4443ab4904034b2cca68c0193c1a12091b4152802431fe856c0a96e0202093ca588802410de219c042a6937bd9434661cd1
private def o71q0x71 : List Note := unpackNotes 70 588 92 90 582 582 0x1600000018128312c5c5ae2c5c60201ad800000300a80048009072083c684513c2a40340805accac7f0dc1808f5f460018ac274062b09b00486e48e500482a71a19a9a194d512fc17105e8d1b806f10ce05aeb26978a44e3701d4050c02996e5043414e40b6028f004f87dc24b02f1a800000180482a71a19c87da2b5122385105e8d1b806f10ce05aeb26978024ba901d4050c02996e5065f9a74000000c16c051e009f0fb80402d6603fd0ad80a96e027253f573446e7f5417a346e01bc433816bac9a5e234b434000000c0ea0286014cb7280402d660064f068101168a078513f80ff42b602a5b809aa8b7b210fc50f50e29fd5ac037886702d7593404100b578000001810f0107a3e2d25cbc0b329a30032783464601098898899e8b01fe856c054b7010d9553c929a2e18a1d01
private def o71q0x72 : List Note := unpackNotes 63 588 92 89 581 582 0x58000000604a0c5497cef162e30100d6c2e4a0100a847afa30048009072e2f0f88a27854806d6100b5982f468dc06f10ce0b5d64d052271b81d4050c0532dca122b8154802409f0fb9ab4329aa25f82e20ff42b6054b7012f013a82417a346e037886705aeb2680092ea40ea028602996e5093879034000000c02409f0fb9c8fb456a24470a20ff42b6054b7012f2ae0fa417a346e037886705aeb268234b434000000c1d4050c0532dca02016b30064f0682022d14e45a494511b9fd507fa15b02a5b8097a4280fa0a7f5670000003037886705aeb2680805acc0f0107a0b4972f05994d180327834180426222975ee0e87e287a804822a5b8080c4661d7e0000006022084dd47602d248f5b8034103278340529dc699a2e18a1d05
private def o71q0x73 : List Note := unpackNotes 54 588 92 25 581 581 0x440cb2cf000000302500000000d3f7cc162e30100da903313e0150750142014cb72015c0aa002404f87d8d69309b0513c2a403478c7e3817a346c037886605aeb2600092ea00ea028402996e4070f204004809f0fb01c0665097e0b881fe85680a96e000ab83e805e8d1b00de219816bac9808d2d0803a80a100a65b9092e6e350000000c0244197c180a76190488e1440ff42b4054b700090a03e029fd5a806f10cc0b5d64c08f5d54000000303a80a104197c18166534400c9e0c06010983a530ba608dcfeaae1fe85680a96e0044330ebe000000602204dd4746878083c0406fea70e2cca6880193c180c0213007a50a316b2a6991d35
private def o71q0x74 : List Note := unpackNotes 51 588 92 26 584 582 0x675e941abd7278d250352c1b2de4800000181280a65b9188e8d554162e30100d6c40cc4f805406f10cc05aeb2609072b59a009014cb723930c0bfc289e15201b58f18fc700ff42b402a5b80024280f80996b65006f10cc05aeb26090182bc4009014cb7235070199425f82e20064f0601804260bc2267a2807fa15a0152dc00121407c029fd5a8037886602d759304854dcb200000030090832f832d09129a424470a20064f06018042608c0050b5007fa15a0152dc010890a03e0101667ca0000006040de2198d8832f83004dd47403c041e001bfa9c4448a8e008dcfea8100c9e0c0212086a10000000180a821a1247ad80341026ea3a020f010780424162274b2a6991d39
private def o71q0x75 : List Note := unpackNotes 44 588 92 26 581 582 0xca6080c77278d250352c02e611800000181280de219988e8d554162e30100d6c167e3f80540ff42b402a5b8009011964e00901bc4333930c0bfc289e15201a1065f065616653440064f0601804260044cf4500ff42b402a5b80090794b1000901bc4333514cda1c25f82e2013751d00f01078006fea72f0b329a2003278300c0213000050b5007fa15a0152dc0048856c58000000300901bc4332103df44024470a2013751d00f0107803e7208170b329a200327830a86010980148132f180000006012080605a50f0a59cba22088ffe804290f5e00f414dd7ac460961d69
private def o71q0x76 : List Note := unpackNotes 39 588 92 26 581 582 0x32982031dc9e34940d4b00b9846000000604a054b7006228ad68058b8c04035b059f8fe0150064f060180426024424ff980240a96e00e49ff3250a27854806d620cbe0c013751d00f0107808c4c3e03b37edc0064f0601804260241f97a180240a96e00c4533687097e0b88088ffe80683fc42b15e1e32009ba8e8078083c046261f014ede0e003278300c02130004cbc6000000180480302d28884f5b46122385102088ffe805200af5280241026ea3a020f01078062086a10000000180a82901dd8540120814dd7ac460961d69
private def o71q0x77 : List Note := unpackNotes 34 588 92 26 581 582 0xca6080c77278d250352c0f202b00000018128032783188a2b5a0162e30100d6c086a0f005404dd47403c041e090c126f20090064f063927fcc94289e15201a00c0b4a5614b39740223ffa01a0ff100af0f19004dd47403c041e0903645920090064f062d2472dd825f82e21c0e8ca28484e7ba0030abe36a2e14b39740223ffa190d07f88261a679a4013751d00f010783416d2030000001804820193c180523f855c0911c288048290534f0c01a0c41c6f04c46095dd89
private def o71q0x78 : List Note := unpackNotes 30 588 92 26 581 581 0x1a86c405dc9e34940d6209cc164000000c0940193c18130ed1e162e30100da87d635f00a809ba8e8078083c00d916480240193c1869986966144f0a900d0a3f971014b39740223ffa01a0ff100699e69004dd47403c041e00b6901001200c9e0c344aafb7097e0b88e0746514484e7ba00204204141852ce5d0088ffe808683fc4020835e6c0813751d020f010780d42c6186d6841a9da9
private def o71q0x79 : List Note := unpackNotes 27 588 92 26 580 582 0x3286c405dc9e34940d4b01ad86a000000604a026ea3a624c3b47858b8c04035b0488bf6015052ce5d0088ffe82400af52802404dd474e4cc34b30a2785480682035ad189c558ad8803a328a0273dd00021020a029672e80447ff41211da0a0012026ea3a13268b1c6097e0b88048203c898006423f62300482074651404273dd000c835112a00904111ffd0082c6186d6841a9da9
private def o71q0x80 : List Note := unpackNotes 23 588 92 26 580 582 0x650d880bb93c69281a96035b0d4000000c094088ffe8c47d9c030b17180806b609117ec02a03a328a0273dd0048634f630048111ffd14962b44e144f0a900d0406b5a30d8756099003c8980645d72f7098dedc110074651404e7ba0006a22540120447ff434bc8fc812fc1710150407913000c80f6ec800d06418ec68d6841a9dad
private def o71q0x81 : List Note := unpackNotes 19 588 92 26 581 582 0xca1b10177278d250352c18f685000000181280e8ca2988fb3806162e30100d6c39ad4c00541d5826400f226009047ec4600901d19451d2c5689c289e15201a0a42fab400048212493cc043dc657008473b7d0b0eac132007913004824d0aa00486074651444ec55f4e980319dd1
private def o71q0x82 : List Note := unpackNotes 18 588 92 25 580 69 0x6ba49292e4f1a4a06b105b670c000000c094a0e8ca28554eec8858b8c0403620d6bbe0054a3ab04c8503c89802849a154009283a328a166933180289e15202a12493cc0f7195c0018b5003ab04c803c898006919f000903a328a093d2d8e980319dd1
private def o71q0x83 : List Note := unpackNotes 17 588 92 25 580 70 0x65d249497278d250352c16d9c30000003025140f22602949dfdf058b8c04035b06b5df002a289249e60a3dc657048e7aa92009140f22600d5266300513c2a405411a2ad090dc6fa802424927981ee32b80c831f600901e44c00679732e980319dd1
private def o71q0x84 : List Note := unpackNotes 14 588 92 25 581 70 0x32e924a4b93c69281a9620b6c800000018128a24927992a4efef82c5c60201a495161e40156c7eb7150508d1568141b8df50048a24927988c6c0e508289e15204a08d1568017a34e00909249e60679732e980319dd1
private def o71q0x85 : List Note := unpackNotes 11 588 92 25 580 69 0x197492525c9e34940d5620b6c800000018129423455a325d8a970b1718080694a8b0f200a8124cc70379bc10f34fa9ac012508d15686ec2defa0513c2a40c521e723ee980319dd5
private def o71q0x86 : List Note := unpackNotes 10 588 92 25 580 69 0x35c28cfb7278d2503588636284000000604a508d15684ab018182c5c60201a02ee85002a049331c0de6f040cc42e1d0049423455a131a31d8fdcf3c1e05
private def o71q0x87 : List Note := unpackNotes 9 588 92 25 580 69 0x3535526b7278d2503588b7129a000000604a508d15682cd8f188058b8c0408409266381bcde0806de71a0090468ab408cf748fdcf3c1e05
private def o71q0x88 : List Note := unpackNotes 9 588 92 25 579 69 0xaa6aa4d6e4f1a4a06ab097dcac000000c094a092663917c59e7858b8c04084352e1180e69580002c2d6009024998e08cf748fdcf3c1e05
private def o71q0x89 : List Note := unpackNotes 8 588 92 25 580 69 0x2a9aa935b93c69281aac25f72b000000302528734ac035a57576162e30102103cd3f624275c6600d0734ac00410520fdcf3c1e05
private def o71q0x90 : List Note := unpackNotes 7 588 92 25 580 69 0x114d549adc9e34940d4e190c180000001812941e69fb1b3df1ad6162e3010250275c6600d03cd3f60410520fdcf3c1e05
private def o71q0x91 : List Note := unpackNotes 5 64 64 25 580 581 0x32618b6a8e67c6c90d1c402365011203cd3f6000477c6b5817178e00483a0eecf03fb9f3e00e8a
private def o71q0x92 : List Note := unpackNotes 4 588 64 25 580 3 0x8618b6a8e67c6c901a91008d940409528c571c001289723c44ffd6e0e39
private def o71q0x93 : List Note := unpackNotes 4 588 64 24 579 68 0x9618b6a8e67c6c901a816429c0204a7d736d00089723c44ffd6e0e39
private def o71q0x94 : List Note := unpackNotes 4 588 64 24 579 68 0xd26f1f98e67c6c901a8d423260204a7d736d00089723c44ffd6e0e39
private def o71q0x95 : List Note := unpackNotes 4 588 64 24 579 68 0x926f1f98e67c6c901a8cf36400204a149d1300089723c44ffd6e0e39
private def o71q0x96 : List Note := unpackNotes 4 588 64 24 579 68 0xd140c698e67c6c901a883a0000204a149d1300089723c44ffd6e0e39
private def o71q0x97 : List Note := unpackNotes 4 588 64 24 579 68 0xd3e00140e67c6c901a8c491f60204a149d1300089723c44ffd6e0e39
private def o71q0x98 : List Note := unpackNotes 4 588 64 24 579 68 0x93e00140e67c6c901a81cfb9a0204a15488380089723c44ffd6e0e39
private def o71q0x99 : List Note := unpackNotes 3 64 349 23 580 67 0x57c0028393c6928d039f734249bdc26913fd6c10e9e
private def o71q0x100 : List Note := unpackNotes 2 11 28 23 580 2 0x13e00141c9e34901a26831b344ff5af730
private def o71q0x101 : List Note := unpackNotes 2 11 28 24 579 2 0x950cb9c7278d2406811fee044ff5af730
private def o71q0x102 : List Note := unpackNotes 1 11 28 24 3 579 0x26631c7619d8f874a
private def o71q0x103 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874a
private def o71q0x104 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874a
private def o71q0x105 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874a
private def o71q0x106 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874a
private def o71q0x107 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874a
private def o71q0x108 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874a
private def o71q0x109 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874a
private def o71q0x110 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874a
private def o71q0x111 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874a
private def o71q0x112 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874a
private def o71q0x113 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874a
private def o71q0x114 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874a
private def o71q0x115 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874a
private def o71q0x116 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874a
private def o71q0x117 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874a
private def o71q0x118 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874a
private def o71q0x119 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874a
private def o71q0x120 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874a
private def o71q0x121 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874a
private def o71q0x122 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874a
private def o71q0x123 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874a
private def o71q0x124 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874a
private def o71q0x125 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874a
private def o71q0x126 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874a
private def o71q0x127 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874a
private def o71q0x128 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874a
private def o71q0x129 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874a
private def o71q0x130 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874a
private def o71q0x131 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874a
def plan71q0 : List Round := [(10,o71q0x0),(61,o71q0x1),(119,o71q0x2),(348,o71q0x3),(543,o71q0x4),(1166,o71q0x5),(2947,o71q0x6),(3848,o71q0x7),(7809,o71q0x8),(11774,o71q0x9),(14245,o71q0x10),(20332,o71q0x11),(32877,o71q0x12),(50489,o71q0x13),(57691,o71q0x14),(83963,o71q0x15),(105882,o71q0x16),(118326,o71q0x17),(162292,o71q0x18),(197743,o71q0x19),(261426,o71q0x20),(368872,o71q0x21),(433585,o71q0x22),(468962,o71q0x23),(546165,o71q0x24),(588159,o71q0x25),(679364,o71q0x26),(1083936,o71q0x27),(1227083,o71q0x28),(1467814,o71q0x29),(1555421,o71q0x30),(2053685,o71q0x31),(2166190,o71q0x32),(2531555,o71q0x33),(2941299,o71q0x34),(3240818,o71q0x35),(3732271,o71q0x36),(4277607,o71q0x37),(4472013,o71q0x38),(5545264,o71q0x39),(5781200,o71q0x40),(6275577,o71q0x41),(6534330,o71q0x42),(8258831,o71q0x43),(10304056,o71q0x44),(11063491,o71q0x45),(11458577,o71q0x46),(12280398,o71q0x47),(13595036,o71q0x48),(14055844,o71q0x49),(16538025,o71q0x50),(18176960,o71q0x51),(19934794,o71q0x52),(21817143,o71q0x53),(22473252,o71q0x54),(24530581,o71q0x55),(25978498,o71q0x56),(26726033,o71q0x57),(30708545,o71q0x58),(37011975,o71q0x59),(38978966,o71q0x60),(39991354,o71q0x61),(42075163,o71q0x62),(50015053,o71q0x63),(53741324,o71q0x64),(60409697,o71q0x65),(61814515,o71q0x66),(64697512,o71q0x67),(69209634,o71q0x68),(75588028,o71q0x69),(80653661,o71q0x70),(85969737,o71q0x71),(89656928,o71q0x72),(95408521,o71q0x73),(103502487,o71q0x74),(107737340,o71q0x75),(116595554,o71q0x76),(128423603,o71q0x77),(130893217,o71q0x78),(143779788,o71q0x79),(146467188,o71q0x80),(154755766,o71q0x81),(160473625,o71q0x82),(169345680,o71q0x83),(181741270,o71q0x84),(188188231,o71q0x85),(191475284,o71q0x86),(198178383,o71q0x87),(219346552,o71q0x88),(234371394,o71q0x89),(242166869,o71q0x90),(258339575,o71q0x91),(266723142,o71q0x92),(279679019,o71q0x93),(307000902,o71q0x94),(311742141,o71q0x95),(356925699,o71q0x96),(373025107,o71q0x97),(401060175,o71q0x98),(418622279,o71q0x99),(436754938,o71q0x100),(442928057,o71q0x101),(461840496,o71q0x102),(494699149,o71q0x103),(515237580,o71q0x104),(536408990,o71q0x105),(543609010,o71q0x106),(565644440,o71q0x107),(588343089,o71q0x108),(603850478,o71q0x109),(611718133,o71q0x110),(660550758,o71q0x111),(703429984,o71q0x112),(712250315,o71q0x113),(730139562,o71q0x114),(757602647,o71q0x115),(785833279,o71q0x116),(795416501,o71q0x117),(854769496,o71q0x118),(875272801,o71q0x119),(906716613,o71q0x120),(949950439,o71q0x121),(1006145595,o71q0x122),(1052867449,o71q0x123),(1113536148,o71q0x124),(1163928766,o71q0x125),(1202831123,o71q0x126),(1242700611,o71q0x127),(1269825410,o71q0x128),(1325404700,o71q0x129),(1368271485,o71q0x130),(1397421386,o71q0x131)]
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good6q0 : Segment.Describes 6 13 1330644130 1417710524 10 (result 6 13 plan6q0).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good71q0 : Segment.Describes 71 13 1330644130 1417710524 10 (result 71 13 plan71q0).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem value0 : ones 6697415 (unionWord (result 6 13 plan6q0).2 (result 71 13 plan71q0).2)=6626818 := by decide +kernel
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Split87
open Net Net.Local Finset
open scoped Classical
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem actual0 : ((range 6697415).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(1330644130+(13*i+0))+87))).card=6626818 := by
  calc
    _ = _ := Segment.class_count (M:=13) (L:=1330644130) (R:=1417710524) (t:=0) (j:=6) (k:=71) (r:=87) (len:=6697415)
      (by decide) (by decide) good6q0 good71q0 (by decide +kernel) (by intro i h;omega)
      (by decide) (by decide +kernel) (by decide)
    _ = _ := value0
end PrimeFourthUniversal.Cross.Split87
namespace PrimeFourthUniversal.Cross.Net.Local
private def o6q1x0 : List Note := unpackNotes 2 71 0 2 2 2 0x92e94
private def o6q1x1 : List Note := unpackNotes 15 582 69 68 68 68 0x95d5d01c1c865000000000001e9752a81
private def o6q1x2 : List Note := unpackNotes 27 582 70 70 582 70 0x3416e594504305040a08141028205ec0be8a1850412084de081411aee1b2000143000000001830500108ba8281
private def o6q1x3 : List Note := unpackNotes 37 582 71 71 583 582 0x5a071ed7404560435831b4283008010020902120239ce4d492005e000000a0c02412002a226408060601418100401004010040100401005942ea08281
private def o6q1x4 : List Note := unpackNotes 43 582 72 72 584 582 0x29019fa945b011549818950503120212011ac7abb89a0ac06000503000024120e4292400bc0001800140c02412002a5919020180c0140c080200802008020080200802a105d410281
private def o6q1x5 : List Note := unpackNotes 44 582 72 73 584 582 0x5680d8d3a4eb4d6c2a00c00a0624120d447713400ac0028180001201890722494920002f00003002818048240064951902008060180080200802008020080200ac20ba820281
private def o6q1x6 : List Note := unpackNotes 44 582 72 74 579 582 0x36220eb4d6c2a000503120906a00dc4d002b0005030000240189072214a4900017800000c0241200325546408020180600200802008020080200802e14175040281
private def o6q1x7 : List Note := unpackNotes 44 582 72 75 579 581 0x50300feb4da854000503000c481207ae2680000028180003000481228a524800003000000140c048240049ba8c82010080281820100804020100804060061274175080281
private def o6q1x8 : List Note := unpackNotes 44 582 72 76 579 582 0x281b1001d69ad854000281890480066a0fd713400ac000503000030048241c8da4a490000032f00000050300904800c9234640802018060020080200802008020080295d05d4100281
private def o6q1x9 : List Note := unpackNotes 44 582 72 76 579 582 0xa06c417b5a6b6150000a0624120019a8c85c4d002b000140c0000c0120907247d29240005e00000300904800ca5446408020180600200802008020080200802e2105d4100281
private def o6q1x10 : List Note := unpackNotes 44 582 72 77 579 582 0x281b10b86b4d6c2a0000a0624003120d443571341580000281800012001890724a09492005e00000030002818048240054e151902018006000503020080200802008020080200a2320ba8200281
private def o6q1x11 : List Note := unpackNotes 44 582 72 77 579 581 0x50303f9ad36a1500005030003120491f2e268000000a06000600004812702949200006000000005030120900128848c820100800a0608040201008040201018006186d05d4200281
private def o6q1x12 : List Note := unpackNotes 44 582 72 78 579 581 0x140c117b5a6d40019500002818090246deb89a0006000000a0600000481243e4a490000000000140c048240000624c2e8c8201008005030402010080402010080c00184f020ba8400281
private def o6q1x13 : List Note := unpackNotes 44 582 72 78 579 582 0xa06c46c0d69ad80032a0000503120906a42d5c4d00032b00000281800012090726134a4900001978000000050300904800aa7711902018003000140c080200802008020080200802f2a41750400281
private def o6q1x14 : List Note := unpackNotes 44 582 72 79 579 582 0x281b11079ad35b00032a00002818904835180571341580001800012090724ec25248017800000600000a060120900153c9d19020180018000503020080200802008020080200a2a882ea0800281
private def o6q1x15 : List Note := unpackNotes 44 582 72 79 579 582 0x281b117c9ad35b0a80000a0624000c48352719713400ac0000a0600004800189072791a5248000bc0000030000a0601209001945451902008060180080200802008020080200b27282ea0800281
private def o6q1x16 : List Note := unpackNotes 44 582 72 79 579 582 0xa06c49b66b4d6c2a000028189048353c41713415800000a06000048001890728a6a5248017800000030000a0601209001564d919020180018000503020080200802008020080200bf9e82ea0800281
private def o6q1x17 : List Note := unpackNotes 44 582 72 80 579 581 0x140c1e02d69b50a800005030000624092276b89a0000000503000060000481264c92924000018000000002818090480093f968c820100800140c100804020100804020300018471a82ea1000281
private def o6q1x18 : List Note := unpackNotes 44 582 72 80 579 581 0x140c2258d69b500019500000a06024093240b89a00018000000a060000048127f1d29240000000000140c04824000018947128c820100800140c100804020100804020300018618682ea1000281
private def o6q1x19 : List Note := unpackNotes 44 582 72 80 579 581 0x28186445ad36a00032a0000140c048127ed571340000000a060000048128e1129240000000000140c048240000189617e8c820100800140c10080402010080402030001876d482ea1000281
private def o6q1x20 : List Note := unpackNotes 44 582 72 81 579 582 0x281b11fa76b4d6c00032a00000a0624120d48dcd713400000cac0000281800012090726176949200000032f00000002818048240064ed991902008060180080200802008020080200a74620ba82000281
private def o6q1x21 : List Note := unpackNotes 44 582 72 81 579 582 0x281b123646b4d6c00032a00000a0624120d4c2a571341580000028180001800120907276c49492005e00000003000028180482400553a25190201800060000503020080200802008020080200b76aa0ba82000281
private def o6q1x22 : List Note := unpackNotes 44 582 72 82 579 582 0x281b1184d35a6b615000002818900006241a8ed41713400ac0000140c0000900006241c93a1529240005e00000030000140c0241200326ed2464080201806002008020080200802008028247417504000281
private def o6q1x23 : List Note := unpackNotes 44 582 72 82 579 581 0x140c1da0b5a6d42a0000050300001890249ce6b89a0000000140c00006000048126ece4a490000000c00000000a0602412002504868c82010080005030402010080402010080c000184674a0ba84000281
private def o6q1x24 : List Note := unpackNotes 44 582 72 82 579 582 0x281b12731b5a6b615000002818900006241a9baf1713400ac0000140c0000030048241ca0901292400000032f0000000140c0241200328ce546408020180600200802008020080200802a41b417504000281
private def o6q1x25 : List Note := unpackNotes 44 582 72 82 579 581 0x140c3756b5a6d42a000060000281809025045cb89a000003000000a060000048128ce14a490000000c00000000a06024120025482e8c82010080005030402010080402010080c00018585d20ba84000281
private def o6q1x26 : List Note := unpackNotes 44 582 72 82 579 582 0xa06c5043ed69ad800032a00000503120906a8ccf5c4d056000000503000018001209072a4144a490000019780000000050300904800aac2d9190201800030000140c080200802008020080200802cc21417504000281
private def o6q1x27 : List Note := unpackNotes 44 582 72 83 579 582 0x281b123301ad35b0a800000a06240000c483529009713400ac00000a06000018001209072585925248000bc000000300000a06012090019330791902008060180080200802008020080200a8b6482ea08000281
private def o6q1x28 : List Note := unpackNotes 44 582 72 83 579 581 0x5030a3f36b4da800019500000140c0481258502e268000000028180000600004812660d25248000000300000000140c04824004a8b5c8c82010080002818201008040201008040600006170b6417508000281
private def o6q1x29 : List Note := unpackNotes 44 582 72 83 579 582 0x281b12c245ad35b0a800000a06240000c4835330217134158000000a06000018001209072a2d5a52480000065e000000000a060120900155c2c91902018000180000503020080200802008020080200b721682ea08000281
private def o6q1x30 : List Note := unpackNotes 44 582 72 83 579 582 0x281b132fe1ad35b0a800000a06240000c4835516657134158000180001209072b8572524801780000006000000a060120900156e4211902018000180000503020080200802008020080200ba6bc82ea08000281
private def o6q1x31 : List Note := unpackNotes 44 582 72 84 579 582 0x281b128b12d69ad854000c48241a9709c5c4d056000000140c0000000612090726e411292400bc0000001800000140c02412002a74d6d19020180000c0000140c0802008020080200802008029a45905d410000281
private def o6q1x32 : List Note := unpackNotes 44 582 72 84 579 581 0x140c2e11ad69b50a8001809024dc792e26800000600000481274d5d292400000180000000002818090480094d2248c8201008000140c1008040201008040203000018515ca82ea10000281
private def o6q1x33 : List Note := unpackNotes 44 582 72 84 579 581 0x140c371c6d69b50000195000000a06024093a68ab89a0000180000000a060000048129a439292400000000000140c0482400000189515c28c8201008000140c10080402010080402030000185f15c82ea10000281
private def o6q1x34 : List Note := unpackNotes 44 582 72 84 579 582 0xa06c4e99b35a6b6000032a00000140c48241aa68fd5c4d00000cac00000028180001209072a2b75292400000197800000000140c02412002abe2a919020180000c0000140c080200802008020080200802dcf3105d410000281
private def o6q1x35 : List Note := unpackNotes 44 582 72 84 579 582 0x281b14d1dcd69ad80000ca800000503120906aa2b2d713400ac0000050300000600048241caf8a64a4900017800000030000050300904800cb73c946408020180600200802008020080200802f373105d410000281
private def o6q1x36 : List Note := unpackNotes 44 582 72 85 579 582 0x281b128abc6b4d6c2a000000a062400003120d4be251713415800000028180001200001890726e78a9492005e000000003000002818048240054f372519020180000600000503020080200802008020080200a30bc20ba820000281
private def o6q1x37 : List Note := unpackNotes 44 582 72 85 579 582 0x281b12f8846b4d6c2a000000a0624120d4dcec9713400ac00000281800012000018907279b8a94920002f00000003000002818048240065185d51902008060180080200802008020080200a82aaa0ba820000281
private def o6q1x38 : List Note := unpackNotes 44 582 72 85 579 581 0x5030dce8dad36a1500000050300000312049e6d9ae26800000000a06000006000048128c2e2949200000003000000000503012090012a0aa28c82010080000a06080402010080402010180000614ff0105d420000281
private def o6q1x39 : List Note := unpackNotes 44 582 72 85 579 582 0x281b13cda36b4d6c2a000000a062400003120d51857d71341580000002818000018001209072a0a9c949200000065e00000000028180482400554fef119020180000600000503020080200802008020080200b411ea0ba820000281
private def o6q1x40 : List Note := unpackNotes 44 582 72 85 579 582 0x281b14614f6b4d6c2a000000a062400003120d5414f1713400ac000002818000018001209072a7f7094920002f00000003000002818048240065a08e91902008060180080200802008020080200b649120ba820000281
private def o6q1x41 : List Note := unpackNotes 44 582 72 85 579 582 0x281b15052c6b4d6c2a000000a062400003120d54fe99713400ac000002818000120000189072d046c94920002f0000018048240065b247d1902008060180080200802008020080200baed7a0ba820000281
private def o6q1x42 : List Note := unpackNotes 44 582 72 85 579 582 0x281b153f966b4d6c2a000000a0624120d5a088d71341580000002818000120000189072d92369492005e000000003000002818048240055d76b119020180000600000503020080200802008020080200bd5b7a0ba820000281
private def o6q1x43 : List Note := unpackNotes 44 582 72 86 579 582 0x140d89a0851ad35b0a800000140c48241a9b2421713400ac00000140c00009000006241c9d76a129240005e0000000300000140c0241200327ab6c464080201806002008020080200802008029b19d4175040000281
private def o6q1x44 : List Note := unpackNotes 44 582 72 86 579 582 0x503626c8f96b4d6c2a000000503120906a75d955c4d002b00000050300002400001890727ab684a4900017800000c0241200329b19a46408020180600200802008020080200802c182a4175040000281
private def o6q1x45 : List Note := unpackNotes 44 582 72 86 579 582 0x5036275d866b4d6c2a000000503120906a7ab555c4d056000000050300002400001890729b1964a49002f000000000c0000050300904800ab0609d19020180000300000140c080200802008020080200802cfc5c4175040000281
private def o6q1x46 : List Note := unpackNotes 44 582 72 86 579 581 0x140c3d5a335a6d42a0000005030000018902536308b89a00000000140c00000600004812c18234a49000000180000000000a060241200259f8b08c820100800005030402010080402010080c0000186b98a20ba840000281
private def o6q1x47 : List Note := unpackNotes 44 582 72 86 579 581 0x140c4d8bab5a6d4000019500000028180902583022b89a00000600000000a06000004812cfc544a49000000000000140c04824000000625ae6208c820100800005030402010080402010080c00001873502a0ba840000281
private def o6q1x48 : List Note := unpackNotes 44 582 72 86 579 581 0xa06306009ad36a00000ca800000140c04812cfc425c4d000000000a06000004812d730b4a49000000000000140c04824000000625cd4028c820100800005030402010080402010080c0000187fa85a0ba840000281
private def o6q1x49 : List Note := unpackNotes 44 582 72 87 579 582 0x281b133f0d1ad35b0000032a000000281890483535cbe9713400000656000000028180001209072734fea524800000065e0000000000a060120900153fd41d190201800001800000503020080200802008020080200a0ff0282ea080000281
private def o6q1x50 : List Note := unpackNotes 44 582 72 87 579 582 0x281b135cbadad35b0000032a000000281890483539a7ad71341580001800012090727fa81a52480178000000060000000a0601209001541fdf9190201800001800000503020080200802008020080200a6d2b482ea080000281
private def o6q1x51 : List Note := unpackNotes 44 582 72 87 579 582 0x281b139a771ad35b0a8000000a062400000c48353fd3c5713400ac000000a06000048000018907283fbd25248000bc00000003000000a060120900194da55d1902008060180080200802008020080200aaaba482ea080000281
private def o6q1x52 : List Note := unpackNotes 44 582 72 87 579 582 0xa06c4ff4e16b4d6c2a000000281890483541fd9d713400ac000000a0600004800001890729b4a9a5248000bc00000601209001955573d1902008060180080200802008020080200aecc0882ea080000281
private def o6q1x53 : List Note := unpackNotes 44 582 72 87 579 582 0xa06c507f586b4d6c2a00000028189048354da50171341580000000a060000480000189072aaae5a52480178000000003000000a060120900155d9805190201800001800000503020080200802008020080200b3374082ea080000281
private def o6q1x54 : List Note := unpackNotes 44 582 72 87 579 582 0xa06c5369316b4d6c2a00000028189048355556e1713400ac000000a060000480000189072bb2fea5248000bc00000003000000a06012090019666e751902008060180080200802008020080200b4c18c82ea080000281
private def o6q1x55 : List Note := unpackNotes 44 582 72 87 579 582 0xa06c5555a96b4d6c2a00000028189048355d97a971341580000000a060000480000189072ccdcca52480178000000003000000a0601209001569830d190201800001800000503020080200802008020080200b995ec82ea080000281
private def o6q1x56 : List Note := unpackNotes 44 582 72 87 579 581 0x5031765db6b4da854000000503000000c4812ccdc3ae26800000000281800000600004812d305fa524800000060000000000140c04824004b995e48c82010080000281820100804020100804060000061e7e094175080000281
private def o6q1x57 : List Note := unpackNotes 44 582 72 87 579 582 0x281b1666dddad35b0a8000000a062400000c48356982b5713400ac000000a060000018001209072e6577a5248000000032f000000000a0601209001979f8151902008060180080200802008020080200bebd4e82ea080000281
private def o6q1x58 : List Note := unpackNotes 45 582 90 90 584 582 0x5d7cb0282f2c0a0cca000000a000001b10d304ea0000569ad8540000000a000001890000006241a8732b7500001c4d056000000005000000c000000600048241c879f80500000a49002f0000000000c0000005000000c02412002a1f5ea4400001902018000003000000140000030200802008020080200802008902d49000001750400000281
private def o6q1x59 : List Note := unpackNotes 45 582 90 90 579 581 0x22960506e581419940000014000003039959c800015a6d400000195000000028000006024090f3ef7a0000389a0000000001400000300000018000120487d7a8100000a4900000001800000000000a0000018090480091205a7200000c8201008000005000000c10080402010080402030000006056e2c4800000ba8400000281
private def o6q1x60 : List Note := unpackNotes 45 582 90 90 579 581 0x22960506e58141994000001400000303cfbc0800015a6d400000195000000028000006024090faf4720000389a0000006000000000a0000018000012048902d2900000a4900000000000001400000301209000000018915b8af200000c8201008000005000000c1008040201008040203000000605b80da800000ba8400000281
private def o6q1x61 : List Note := unpackNotes 45 582 90 90 579 581 0x114b028372c0a0cca000000a00000181f5e7f40000ad36a000000ca800000014000003012048902ce100001c4d0000000000a0000018000012048adc56500000a4900000000000001400000301209000000018916e034a00000c8201008000005000000c1008040201008040203000000605de142800000ba8400000281
private def o6q1x62 : List Note := unpackNotes 45 582 90 90 579 581 0x8a58141b960506650000005000000c120594a0000569b50a800000014000003012048adc51d00001c4d0000000000a0000018000012048b7019100000a4900000000000001400000301209000000018917784ea00000c8201008000005000000c10080402010080402030000006062c58c800000ba8400000281
private def o6q1x63 : List Note := unpackNotes 45 582 90 90 579 582 0xb4b028372c0a0cca000000a000001b115b89ca0000569ad80000032a00000005000000c48241a8b7014d00001c4d00000032b0000000028000006000048241c8bbc26500000a490000000197800000000005000000c02412002a3162c2400001902018000003000000140000030200802008020080200802008ead239000001750400000281
private def o6q1x64 : List Note := unpackNotes 45 582 90 90 579 581 0x22960506e58141994000001400000305b8088800015a6d40000019500000002800000602409177843a0000389a0000006000000000a0000018000012048c58af900000a4900000001800000000000a0000018090480091d5a45200000c8201008000005000000c1008040201008040203000000607e2876800000ba8400000281
private def o6q1x65 : List Note := unpackNotes 45 582 90 90 579 582 0x2d2c0a0dcb02833280000028000006c45de0f0800015a6b6000000ca800000014000003120906a3162ac400007134158000000006000048241c8ead21d00000a490000000197800000000005000000c02412002a3f14374000019020180000030000001400000302008020080200802008020091b9fc9000001750400000281
private def o6q1x66 : List Note := unpackNotes 45 582 90 90 579 582 0x2d2c0a0dcb02833280000028000006c462c53a800015a6b615000000028000006240000018906a3ab47540000713400ac00000014000003000000180012090723f14334000029240005e0000000030000001400000300904800c91b9fbd00000640802018000001800802008020080200802009223845000001750400000281
private def o6q1x67 : List Note := unpackNotes 45 582 90 90 579 582 0xb4b0282f2c0a0cca000000a000001b11d5a32a0000569ad8540000000a000001890000006241a8fc508500001c4d002b00000005000000c000090000006241c91b9fad00000a49000178000000000300904800c9223839000006408020180000018008020080200802008020092fc169000001750400000281
private def o6q1x68 : List Note := unpackNotes 45 582 90 90 579 581 0x22960506e58141994000001400000307e2824800015a6d42a00000005000000c000000624092373eca0000389a0000000001400000300000000c001204922382900000a49000000000c0000000000a00000180904800925f82b200000c8201008000005000000c100804020100804020300000060a27852800000ba8400000281
private def o6q1x69 : List Note := unpackNotes 45 582 90 90 579 582 0x2d2c0a0bcb02833280000028000006c48dcf92800015a6b615000000028000006241200000066a488df840000713400ac0000001400000300000000c012090724bf0534000029240000000032f0000000001400000300904800c944f0950000064080201800000180080200802008020080200962e2f9000001750400000281
private def o6q1x70 : List Note := unpackNotes 45 582 90 90 579 582 0xb4b0282f2c0a0cca000000a000001b12446f420000569ad8540000000a000001890000006241a92fc10500001c4d056000000005000000c000000600048241c944f08500000a49002f0000000000c0000005000000c02412002a58b8bb4000019020180000030000001400000302008020080200802008020097aab79000001750400000281
private def o6q1x71 : List Note := unpackNotes 45 582 90 90 579 582 0x2d2c0a0bcb02833280000028000006c497e062800015a6b615000000028000006240000018906a513c0f40000713400ac000000140000030000240000018907258b8b74000029240005e0000000030000001400000300904800c97aab6d0000064080201800000180080200802008020080200993a0fd000001750400000281
private def o6q1x72 : List Note := unpackNotes 45 582 90 90 579 582 0x5a581417960506650000005000000d8944effd00002b4d6c2a00000005000000c48241a962e29100001c4d056000000005000000c000090000006241c97aab5d00000a49002f0000000000c0000005000000c02412002a64e83c400001902018000003000000140000030200802008020080200802009a4f0b5000001750400000281
private def o6q1x73 : List Note := unpackNotes 45 582 90 90 579 581 0x22960505e5814199400000140000030b1712a800015a6d42a00000005000000c000000624092f5562a0000389a00000000014000003000000180001204993a0e100000a4900000001800000000000a000001809048009349e14a00000c8201008000005000000c100804020100804020300000060dff8d8800000ba8400000281
private def o6q1x74 : List Note := unpackNotes 45 582 90 90 579 582 0x2d2c0a0bcb02833280000028000006c4bd556a800015a6b615000000028000006240000018906a64e826400007134158000000006000048241c9a4f09900000a490000000197800000000005000000c02412002a6ffc68400001902018000003000000140000030200802008020080200802009e5f201000001750400000281
private def o6q1x75 : List Note := unpackNotes 45 582 90 90 579 582 0x2d2c0a0bcb02833280000028000006c4c9d02c800015a6b615000000028000006240000018906a693c1440000713400ac00000014000003000000180012090726ffc644000029240005e0000000030000001400000300904800c9e5f1f500000640802018000001800802008020080200802009f9d3f9000001750400000281
private def o6q1x76 : List Note := unpackNotes 45 582 90 90 579 582 0xb4b0282f2c0a0cca000000a000001b1349e0220000569ad8540000000a000001890000006241a9bff14900001c4d056000000005000000c000090000006241c9e5f1e500000a49002f0000000000c0000005000000c02412002a7e74fb40000190201800000300000014000003020080200802008020080200a236add000001750400000281
private def o6q1x77 : List Note := unpackNotes 45 582 90 90 579 582 0x16960505e581419940000014000003626ffc4240000ad35b0a800000014000003120906a797c6640000713400ac00000014000003000024000001890727e74f74000029240005e0000000030000001400000300904800ca236ad10000064080201800000180080200802008020080200a5af345000001750400000281
private def o6q1x78 : List Note := unpackNotes 45 582 90 90 579 581 0x22960505e5814199400000140000030f2f8ae800015a6d42a00000005000000c000000624093f3a72a0000389a00000000014000003000000180001204a236ac100000a49000000000c0000000000a0000018090480094b5e66a00000c8201008000005000000c1008040201008040203000000613345c8800000ba8400000281
private def o6q1x79 : List Note := unpackNotes 45 582 90 90 579 582 0x2d2c0a0bcb02833280000028000006c4fce9aa800015a6b615000000028000006240000018906a88da9e40000713400ac0000001400000300000000c0120907296bcca4000029240000000032f0000000001400000300904800ca668b810000064080201800000180080200802008020080200aa30c39000001750400000281
private def o6q1x80 : List Note := unpackNotes 45 582 90 90 579 582 0xb4b0282f2c0a0cca000000a000001b1446d4720000569ad8540000000a000001890000006241aa5af2e100001c4d056000000005000000c000000600048241ca668b7100000a49002f0000000000c0000005000000c02412002aa8c30b40000190201800000300000014000003020080200802008020080200aafaa45000001750400000281
private def o6q1x81 : List Note := unpackNotes 45 582 90 90 579 582 0x2d2c0a0bcb02833280000028000006c52d7950800015a6b615000000028000006240000018906a99a2ca40000713400ac0000001400000300002400000189072a8c3074000029240005e0000000030000001400000300904800caafaa390000064080201800000180080200802008020080200ad69481000001750400000281
private def o6q1x82 : List Note := unpackNotes 45 582 90 90 579 581 0x22960506e5814199400000140000031334576800015a6d42a00000005000000c0000006240954617aa0000389a00000000014000003000000180001204aafaa2900000a49000000000c0000000000a0000018090480095ad28e200000c8201008000005000000c10080402010080402030000006178b678800000ba8400000281
private def o6q1x83 : List Note := unpackNotes 45 582 90 90 579 582 0xb4b0282f2c0a0cca000000a000001b1546172a0000569ad8540000000a000001890000006241aaafa9e100001c4d056000000005000000c000000600048241cad6946500000a490000000197800000000005000000c02412002abc5b3840000190201800000300000014000003020080200802008020080200b1b1475000001750400000281
private def o6q1x84 : List Note := unpackNotes 45 582 90 90 579 582 0x2d2c0a0bcb02833280000028000006c557d4d0800015a6b615000000028000006240000018906ab5a50740000713400ac0000001400000300000018001209072bc5b344000029240005e0000000030000001400000300904800cb1b14690000064080201800000180080200802008020080200b554701000001750400000281
private def o6q1x85 : List Note := unpackNotes 45 582 90 90 579 582 0x5a581417960506650000005000000d8ad693dd00002b4d6c2a00000005000000c48000003120d578b64480000e2682b00060e89680000060c1d1270002400000189072c6c51640000292400bc002536e7a094db9f8000000a0000018048240055aaa37a800003204c16dc281982db87000000140000030200976e365012edc6c602008020efb8b4041df7158080200b738bc1000001750400000281
private def o6q1x86 : List Note := unpackNotes 44 582 90 90 580 581 0x114b028372c0a0cca000000a0000018bc5b1340000ad36a1500000002800000600000031204b1b141100001c4d00002536e8200000184a6dcfc00009025aaa372800005248c16dc28305b70e0002edc6ca0bb71b18000000a0000018090480096e7176200000c82824b5340a092d4b0200000140000030402b00ffa40ac03fe702011685f32043469518139390f204d02c27830e99a3e2782fa9100000175
private def o6q1x87 : List Note := unpackNotes 43 582 90 91 580 581 0x44960506e58141994000000a000001863627aa0000569b500000032a000000028000006024094d8222100001c4d0c16dc380005db8da400000305db8d8c00009024dce2e84000029244125a9a0824b52c0005807fd20b00ff9c0000002800000605a17cc89160f5d5121a0584f00e99a3e0e267ec400001904cf1d75408d55163810d4b843000000c10734ac10327306864484092663c08d02c27810d35d5f02518ae3a04521c74c08b5a0d78135efa0100000175
private def o6q1x88 : List Note := unpackNotes 38 582 90 91 580 582 0x164b028372c0a0cca0000005000000d89aaa330800015a6b600000065400000005000000c48241aac4586480000e268681613c03a668f9580824b5440000030824b52c0009048353edcffd00000a491462b8e814871d302d6835e56079a7ee0cf1d7540d5516380d4b843000000c0734ac10398343224049331e0681613c54fa62b640000190328a171d44822d683560000018103cd3f701934f0112341925a1b1e241d04eb8ce3411ad2d9d00000175
private def o6q1x89 : List Note := unpackNotes 33 582 64 92 581 582 0xb12c0a0d84d84a464a000000280b11b9c590ab1ad8000000c0150000824b5440448824b52c009000d4cc30aca7068340b09e00ac1a6babe000a315c74002f75d968088a26eab000079a7ee000cf1d75400489fd6c3c00901cd2b040169b84e9f45090433b42ca000c77596fe005c1a6babe0074518ae3a004d239e78ae0048079a7e60244678ebaa002c329ea960049a0734ac1000e1a0584f0012957a02fd0c341069aead8081880b214c804a0845525340b5
private def o6q1x90 : List Note := unpackNotes 30 583 90 27 581 582 0x16258141b2c0a0ca500000010000006c488d73c00000ad1ad81e9cbe0a81a6babc0a315c800000062456767042403cd3f662748df940000388d0526a4e013b5b63270fae6da053e9c74000001875bc68a01a6babc0a315c700e79e2b0900f34fd90a09f8a7000005224102b7ca20106864fb0313b5b6301f5cdb416138b2ee12069aead000000c48a315c70083935a4848203cd3f602149a9380312e82ffc00000ce9
private def o6q1x91 : List Note := unpackNotes 30 583 64 28 583 581 0x1bde39127e5627b3af9ac42d85ae6136129189401e69f9010748df58ac36a0aa34fb002a034d7578001462b900101cf3c56002401e69fb002487edb98703406864fb000276b6c60003eb9b6801d14fa71d00ae33ba7af0000d35d5e000518ae380003935a480090079a7ec009196416b0a09089035533c0012109dadb180020fae6da000404e4d2a00242069aead010428c571c000813280a40048403cd3f600081a193ec0010ba0bff0669
private def o6q1x92 : List Note := unpackNotes 25 583 64 28 580 582 0x1941b7bc0ac4f675f352c2d85ae613612918941462b90016223fda22561ad82a8d3ec00a81f5cdb4000a7d38e80448e95597c004828c571c00b45b5b084703406864fb00460293a2600522540984003f26b4235202240fae6da003a29f4e380026330237d00120a315c7001191fd40881422080a4e898000c8486aa2800d041f5cdb8020641ac28940068321bb8d2400241007c13a0669
private def o6q1x93 : List Note := unpackNotes 22 583 64 28 580 582 0x6506def02b13d9d7cd4b090745f84d84a462503eb9b7005688ff6889586ae072bc6c002a0149d1300025409860106b4235600240fae6da00422dad842381a484215e6800180aa441c000c12e680017144327a808900a4e89800a895026100078b937b2400481f5cdb400374aca5b40510820293a28010206b0a25001a0c85102290671
private def o6q1x94 : List Note := unpackNotes 19 584 64 27 581 581 0xd7c1c49f589ecebe3588cb0dd084d84a461283eb9b70042dad824560d881420ca800a80a4e898002540986010b937b2400241f5cdb40089d25e2f1c06840dafd8c00102a91070004609734000b213321301090149d1300124a8130800195f89d4800483eb9b680018a77cd221ea1
private def o6q1x95 : List Note := unpackNotes 19 584 64 27 579 70 0x32f83893eb13d9d7c6a5862377684d84a46128a052745002b4b6b6091583570fd364c0015140aa441c0028c12e69008521332150009140a4e8980089d25e2f1c0685dafaf0000b297450004ba4688001bf66e501090154883800304b9a0000f6b37a800480a4e89800277cd221ea1
private def o6q1x96 : List Note := unpackNotes 19 584 64 27 579 69 0xd79bf97f589ecebe3588751d0684d84a4612940a4e8a00453a4bc40560d8819a918000a940aa441c0051825cd201147b59bd40024a052744c002a3a9d801c068201d3e8000b297450004ba4688001999bc501090154883800304b9a0000a4a6fc800480a4e898001ade9061ea1
private def o6q1x97 : List Note := unpackNotes 17 584 64 27 580 69 0x35bdf820d627b3af8d6231ca612136129184a50293a2801151d4eb895836213a58e2002a502a9107001460973480451494df9000928149d13000b31465bf8e0441652e8a0009748d10001eb0592021202a9107002432ba3e000680a4e898000dd6a641ea1
private def o6q1x98 : List Note := unpackNotes 15 584 64 27 580 70 0xcb7bf041ac4f675f1a962750fb6136129184a2815488280a54753ae2560d4c0fa93e8005450b29745000a25d234802143d60b2c0024502a9107001b31eb4490e05520e43b6004341652e8a00032ba3e000680aa441c000dd6a641ea1
private def o6q1x99 : List Note := unpackNotes 12 584 64 27 580 69 0x196f7e083589ecebe35589d43ed84d84a4612944ba469005d31c1838560d781f527d000ad429a2d90001884200012caa157440025a25d2344004b5abd523621484d22c9001148b2d95c1ea5
private def o6q1x100 : List Note := unpackNotes 11 584 64 27 580 69 0x32defc106b13d9d7c6ab0b2819d09b0948c25285345b300aa6383070ac1a51397c2a0015019dd39000200778402391027c98004a429a2d9000972b418c6c6202ad31e1ea5
private def o6q1x101 : List Note := unpackNotes 10 584 64 27 580 69 0xd6cb7add589ecebe35886f73a184d84a46129429a2d980493c5d776560d047de76000a80cee9c8001003bc2010c7cfa7b40024a14d16c8004b940e3e54d5
private def o6q1x102 : List Note := unpackNotes 10 584 64 27 579 69 0x1ac9c428ab13d9d7c6b115c40db09b0948c25285345b3008a8e9c884ac1a01f4fdf0015019dd390002007784020bb482a8004829a2d9000316b4a654d5
private def o6q1x103 : List Note := unpackNotes 10 584 64 27 579 69 0x32c9c428ab13d9d7c6ab0e96fe909b0948c252819dd3a00a28e9c884ac1a0bc8488001501aa48180011ad5a002081dfb1800480cee9c800316b4a654d5
private def o6q1x104 : List Note := unpackNotes 10 584 64 27 579 69 0x1ac38dc22b13d9d7c6b111b231d09b0948c252819dd3a008aaaec2b8ac1a025f891001501aa48180011ad5a0020690617800480cee9c8002e5017254d5
private def o6q1x105 : List Note := unpackNotes 9 584 64 27 580 69 0x6ab5d215ac4f675f1ac472fb40c26c2523094a06774e8022cd3168ca562101aa48180011ad5a002010a124800480cee9c800234378c54d5
private def o6q1x106 : List Note := unpackNotes 9 584 64 27 579 69 0x1556ba42b589ecebe3558b174c684d84a4612940d524040516e74a7a56210c1139e800048ceb402023e096000480d5240c00234378c54d5
private def o6q1x107 : List Note := unpackNotes 9 584 64 27 579 69 0x1556ba42b589ecebe3558b174c684d84a4612940919d6804d68d9a1e56210943b7080015304140204b84ef800480919d60001da873054d5
private def o6q1x108 : List Note := unpackNotes 8 584 64 27 580 69 0x2aad74856b13d9d7c6ab0160b5309b0948c2528943b6f80a33ac805d95894146b85e0205aea2d000484a1db84001da873054d5
private def o6q1x109 : List Note := unpackNotes 8 584 64 27 579 69 0x455ae90ad627b3af8d5602c16a6136129184a50a35c2f0135ac805d9589407d66d602019f78c8004828d70c4001556c8054d5
private def o6q1x110 : List Note := unpackNotes 6 584 64 27 580 69 0x74c03c7cd627b3af8d4e5017b16136129184a50a35c2f0115ac805d9589407d66d602687e213454e1
private def o6q1x111 : List Note := unpackNotes 5 584 64 27 580 580 0x34c03c7cd627b3af8d5ca02f62c26c252309407d66d6024e8802b854291004c3c254e1
private def o6q1x112 : List Note := unpackNotes 4 585 64 27 580 3 0x4300f1f3589ecebe1a8280bd8b09b0948c129029febd0129cf02398035109
private def o6q1x113 : List Note := unpackNotes 4 585 64 27 579 67 0x298078f9ac4f675f0d45017b1613612918250415ee5008b96aa88035109
private def o6q1x114 : List Note := unpackNotes 4 585 64 27 579 68 0x498078f9ac4f675f0d44808a92136129182502122c4008b96aa88035109
private def o6q1x115 : List Note := unpackNotes 4 585 64 27 579 68 0x498078f9ac4f675f0d43cf013a136129182500b3f91808b96aa88035109
private def o6q1x116 : List Note := unpackNotes 4 585 64 27 579 67 0x298078f9ac4f675f0d43cf013a1361291825082a38c00895f1e10035109
private def o6q1x117 : List Note := unpackNotes 4 585 64 27 579 68 0x498078f9ac4f675f0d42b8577e136129182503cf91d00895f1e10035109
private def o6q1x118 : List Note := unpackNotes 4 585 64 27 579 68 0x498078f9ac4f675f0d40f977521361291825032beed80895f1e10035109
private def o6q1x119 : List Note := unpackNotes 4 585 64 27 579 68 0x68e6dc37ac4f675f0d435fea5a1361291825032beed80895f1e10035109
private def o6q1x120 : List Note := unpackNotes 4 585 64 26 579 67 0x29cdb86f589ecebe1a8d7fa9684d84a460943c664b0046b0f000035109
private def o6q1x121 : List Note := unpackNotes 4 585 64 26 579 68 0x49cdb86f589ecebe1a87fa33504d84a460946f689ac046b0f000035109
private def o6q1x122 : List Note := unpackNotes 4 585 64 26 579 68 0x685b52d1589ecebe1a8398f9984d84a460946f689ac046b0f000035109
private def o6q1x123 : List Note := unpackNotes 4 585 64 26 579 67 0x285b52d1589ecebe1a8398f9984d84a460944bcdb740459418e4035109
private def o6q1x124 : List Note := unpackNotes 4 585 64 25 579 67 0x28b6a5a2b13d9d7c350e63e6613612918252d66a7c0205f40ac035109
private def o6q1x125 : List Note := unpackNotes 4 585 64 90 579 68 0x34589ecebe1a8ce720584d84a46094b59a9f4040be815a035109
private def o6q1x126 : List Note := unpackNotes 3 585 64 25 580 68 0x3659ce40ac39dc594592d66a7c0205f40ac035109
private def o6q1x127 : List Note := unpackNotes 3 585 64 25 579 68 0x491d8a1ec39dc5945925710900205f40ac035109
private def o6q1x128 : List Note := unpackNotes 3 585 64 24 579 68 0x9062605b0e77165164a90f440105f40ac035109
private def o6q1x129 : List Note := unpackNotes 3 585 64 23 579 68 0x12b0aa7cc39dc594592236fd0085f40ac035109
private def o6q1x130 : List Note := unpackNotes 2 8 64 24 580 68 0x266730ce1873b8b20b82fa05601a884
private def o6q1x131 : List Note := unpackNotes 1 8 28 24 3 579 0x4cc638ec33b1f0b2
def plan6q1 : List Round := [(10,o6q1x0),(61,o6q1x1),(119,o6q1x2),(348,o6q1x3),(543,o6q1x4),(1166,o6q1x5),(2947,o6q1x6),(3848,o6q1x7),(7809,o6q1x8),(11774,o6q1x9),(14245,o6q1x10),(20332,o6q1x11),(32877,o6q1x12),(50489,o6q1x13),(57691,o6q1x14),(83963,o6q1x15),(105882,o6q1x16),(118326,o6q1x17),(162292,o6q1x18),(197743,o6q1x19),(261426,o6q1x20),(368872,o6q1x21),(433585,o6q1x22),(468962,o6q1x23),(546165,o6q1x24),(588159,o6q1x25),(679364,o6q1x26),(1083936,o6q1x27),(1227083,o6q1x28),(1467814,o6q1x29),(1555421,o6q1x30),(2053685,o6q1x31),(2166190,o6q1x32),(2531555,o6q1x33),(2941299,o6q1x34),(3240818,o6q1x35),(3732271,o6q1x36),(4277607,o6q1x37),(4472013,o6q1x38),(5545264,o6q1x39),(5781200,o6q1x40),(6275577,o6q1x41),(6534330,o6q1x42),(8258831,o6q1x43),(10304056,o6q1x44),(11063491,o6q1x45),(11458577,o6q1x46),(12280398,o6q1x47),(13595036,o6q1x48),(14055844,o6q1x49),(16538025,o6q1x50),(18176960,o6q1x51),(19934794,o6q1x52),(21817143,o6q1x53),(22473252,o6q1x54),(24530581,o6q1x55),(25978498,o6q1x56),(26726033,o6q1x57),(30708545,o6q1x58),(37011975,o6q1x59),(38978966,o6q1x60),(39991354,o6q1x61),(42075163,o6q1x62),(50015053,o6q1x63),(53741324,o6q1x64),(60409697,o6q1x65),(61814515,o6q1x66),(64697512,o6q1x67),(69209634,o6q1x68),(75588028,o6q1x69),(80653661,o6q1x70),(85969737,o6q1x71),(89656928,o6q1x72),(95408521,o6q1x73),(103502487,o6q1x74),(107737340,o6q1x75),(116595554,o6q1x76),(128423603,o6q1x77),(130893217,o6q1x78),(143779788,o6q1x79),(146467188,o6q1x80),(154755766,o6q1x81),(160473625,o6q1x82),(169345680,o6q1x83),(181741270,o6q1x84),(188188231,o6q1x85),(191475284,o6q1x86),(198178383,o6q1x87),(219346552,o6q1x88),(234371394,o6q1x89),(242166869,o6q1x90),(258339575,o6q1x91),(266723142,o6q1x92),(279679019,o6q1x93),(307000902,o6q1x94),(311742141,o6q1x95),(356925699,o6q1x96),(373025107,o6q1x97),(401060175,o6q1x98),(418622279,o6q1x99),(436754938,o6q1x100),(442928057,o6q1x101),(461840496,o6q1x102),(494699149,o6q1x103),(515237580,o6q1x104),(536408990,o6q1x105),(543609010,o6q1x106),(565644440,o6q1x107),(588343089,o6q1x108),(603850478,o6q1x109),(611718133,o6q1x110),(660550758,o6q1x111),(703429984,o6q1x112),(712250315,o6q1x113),(730139562,o6q1x114),(757602647,o6q1x115),(785833279,o6q1x116),(795416501,o6q1x117),(854769496,o6q1x118),(875272801,o6q1x119),(906716613,o6q1x120),(949950439,o6q1x121),(1006145595,o6q1x122),(1052867449,o6q1x123),(1113536148,o6q1x124),(1163928766,o6q1x125),(1202831123,o6q1x126),(1242700611,o6q1x127),(1269825410,o6q1x128),(1325404700,o6q1x129),(1368271485,o6q1x130),(1397421386,o6q1x131)]
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
private def o71q1x0 : List Note := unpackNotes 2 71 0 2 2 2 0x92e94
private def o71q1x1 : List Note := unpackNotes 15 582 69 68 68 68 0x95d5d01c1c865000000000001e9752a81
private def o71q1x2 : List Note := unpackNotes 28 582 70 70 582 70 0xd05b9651410c141028205040a0817b02fa286141028205045e081411aee1b2000143000000001830500108ba8281
private def o71q1x3 : List Note := unpackNotes 41 582 71 71 583 582 0xb40e3dac8080117810de0c710a0c0200400801002004008e759352002f0000005060000002a226408060601418100401004010040100401005942ea08281
private def o71q1x4 : List Note := unpackNotes 44 583 72 72 584 582 0x1680cfd48d008008bc0400400400428c0c528281802002002002399f5771001780c000a06000000001c852002f00006000503000000110d55191a0281810904820090d282cd
private def o71q1x5 : List Note := unpackNotes 44 583 73 73 584 582 0x2901afd9588040040045e0200200200200200215e1620180239ab49ab40002f00000180140600000e4473880005e001406000000c0000a8e91452740280c0904803bf90cf1
private def o71q1x6 : List Note := unpackNotes 44 584 74 75 584 582 0x5202e0f8d21578588030045e0200200200200200200200200239ab2a6b480005e00000000000c0e420cad0000bc0000001403000003a00638805928032501a335843da1
private def o71q1x7 : List Note := unpackNotes 44 584 75 76 584 579 0x1497942420100100300200215e16200a00c010010010010010010ab37b7220000a00c00000000000018004fcb480000000000000014018001f8ad004a0064a00ccca8a9d5
private def o71q1x8 : List Note := unpackNotes 44 585 76 77 584 582 0xa4052b72ca11008008008bc042bc2c4006008008008008008008e6ac91694a0000301780000280180000000e436739100002801817800600000000003a120fb1690480b09012034c64a229b21
private def o71q1x9 : List Note := unpackNotes 44 585 76 77 584 582 0x290170ff128d4020020022f010010010010010af0b100180200239ab4a7cb480005e00000600000003911ed2940002f00000500300001800000a8c8c7ce34320048090087e2256b45
private def o71q1x10 : List Note := unpackNotes 44 585 77 78 584 582 0xb6bd11b8908a562002800c0117808008008008008008008008008008e6ace13714800bc000000000060002800c007224fd2d2002f000000140060000000030089288664a1128012024015b294c836d
private def o71q1x11 : List Note := unpackNotes 44 585 77 79 584 579 0x4c35e1c452010010af0b1000a0030040040040040040040040042ac887c49400050018000000000000c00000dff714800000000000000500180006004a23dd2ca25002404802b01d55c3a1
private def o71q1x12 : List Note := unpackNotes 44 585 78 79 584 579 0x29dfe785148040042bc2c4002800600800800800800800800800855985f61d40000000a00180000000060000087da24a00028006000000000000000c00946dd9c522500240028006090056f4aa88bd5
private def o71q1x13 : List Note := unpackNotes 44 586 78 80 584 582 0xb404f29fcb1074020022faf0003162000a00180200200200200200200200239ab27739e24005e00002800600000000000019c8611d8750000602f00001400300000000003212216689081202c94000c1280d158d2189a609
private def o71q1x14 : List Note := unpackNotes 44 586 79 80 584 582 0xb405153e2ac82201001178080080085780018b100050006008008008008008e6acf26de5a8000019780000a000c0000000001c89d7d3c4800bc0000300000000003212300e61d40901612000a000c0901a6382aace2659
private def o71q1x15 : List Note := unpackNotes 44 586 79 81 584 582 0x29013271e4e90d4020020022f010010010010010af0b10003004004735645438aba0001780000018000140018000001c87916f2d40002f00014001800000003000001519138ba78506400900900861ba32fe67d
private def o71q1x16 : List Note := unpackNotes 44 586 79 81 584 582 0x2daf3f9fff450a56200050006008bc04004004004004004004004004004735664d7c9da002f000000000003000028003001c88a671574005e0000000028003000000006011251e21bcb10940090090056cb23cdf6a5
private def o71q1x17 : List Note := unpackNotes 44 586 80 81 584 579 0x51c671c72148040042bc2c4000a0006008008008008008008008008559fccdfd2400014000c0000000000001800003261b27680000000000000014000c0000c009489d68ab212801201200aedc66c0b6d9
private def o71q1x18 : List Note := unpackNotes 44 586 80 82 584 579 0x130c2f0c4429008008578588000a00060080080080080080080080085591c4f1c7a00000000a00060000000003000003f8fbfa4800014000c00000000000000030025191fd93b4250024000500030240158d347d6170d
private def o71q1x19 : List Note := unpackNotes 44 586 81 82 584 579 0x13b69ddb5a148040042bc2c400050001802002002002002002002002156617fb0c5400000001400060000000003000004709a38f40000000140006000000000000c00947ed73fa284a004804802b5ecad69b741
private def o71q1x20 : List Note := unpackNotes 44 586 81 82 584 582 0xa4053a2f9d1c832010010af17d880006008008008008008008008008e6aced9b76d880005e0001400060000000000e46175b0c5400000301780005000180000000001911b9e8e3d02402405928000612a22bbc44f66c775
private def o71q1x21 : List Note := unpackNotes 44 586 82 83 584 582 0x16809bb536ed740d008008bc040040040042bc00018b10000a000180200200200239ab274469d1e800bc0000c00002800060000000000e43b61cedb100178000014000300000c000000000e868c2a730c540d2c0120001400030240496ca5a999fa7c1
private def o71q1x22 : List Note := unpackNotes 44 586 82 83 584 582 0xa405048dc1242188040040045e0200200200200200215e1620000c011cd59bb476ed840002f00000000600001400030000072274269d1e80005e0000a00018000000000600005474769f9db5a0e801201200edebbdcabe7e5
private def o71q1x23 : List Note := unpackNotes 44 587 83 83 584 579 0x1467468cea418abc2c400028000300400400400400400400400400400018010ab4121682494000000000000c00000000500006006ecdcddb0800000000000014000180000600000e939cb27472074009004803bcc6e60c52c19
private def o71q1x24 : List Note := unpackNotes 44 587 83 84 584 582 0x148094835a9075042af0b1000030045e0200200200200200200200200239ab233974675a000000a0000c0bc0000000000000c072208fb4124a00017800000000000028000301d0dd799bb6100b250000304a0346621fd6a96ec49
private def o71q1x25 : List Note := unpackNotes 44 587 83 84 584 579 0x96171ac2ed042010010000300200215e1620000a0000c010010010010010010ab29063520f2000000a0000c0000000000000018008ce0d19d680000028000300000000000001045ba0925004a0000604a000028000306663e17871cc7d
private def o71q1x26 : List Note := unpackNotes 44 587 84 84 584 582 0x2d01330833308d02a010011780800857800018b100005000030040040040040040047356585ae585e200000c05e00000000a00006000000039148279483c800000280001af00001800000000000644667e4675a016120000a00006024069ad5b76c8bacccd
private def o71q1x27 : List Note := unpackNotes 44 587 84 84 584 582 0x5202a2d8ea2da2008008008bc040040040042bc2c400006008008008e6accc1dccc2440002f000000c0000140000c0000000722c2c72c2f10000bc0000002800018000030000000a8a948039483a8150024012012ecd0ada580cf1
private def o71q1x28 : List Note := unpackNotes 44 587 84 85 584 579 0x25c2d35c2dd004004004004004004004004004000060040042bc0516b7516d10000000000300000000050000300000660ce6612200000000000500003000003000000015161419617881500240000a000060240258663eeedbad25
private def o71q1x29 : List Note := unpackNotes 44 587 85 85 584 582 0x5a026e42b3721882d008008bc040040040040040040040040042bc00006722e161970b74005e00000000000c00000e4516a728b68800bc0000000000014000060000060008908cc07c6611a08400900480334edc584f30d4d
private def o71q1x30 : List Note := unpackNotes 44 587 85 85 584 582 0x5a0274d773a6c08210085780000cbec40000a0000300400400400400400400400400473566e41f3721a800bc00000000000000301c8b85665c2dd00178000000000001914598ca2da20164a0000182501a3390ab99e776d81
private def o71q1x31 : List Note := unpackNotes 45 587 85 85 584 582 0x2d014d22ba691840a8040045e0200215e00003162000050000180200200200200200239ab3a6b59d361400000c05e0000280000c00000000000e46e40b3721a800bc00003000000000000c8b84de5c2dd00b0900480d0dcb2d08068252432a9c72dcdc5
private def o71q1x32 : List Note := unpackNotes 45 587 85 85 584 579 0xa8ae3d45732054020020020020020000300200216616a000050000180200200215e9a44b4d23280000180000000001400006000000003a6ad9d3614000000018000000000001b8f1cdc86a0024012006e596840345a89b65f544adf9
private def o71q1x33 : List Note := unpackNotes 45 587 86 85 584 579 0x15f15997c57a054020020020020020000300200216616a0000500000c010010010af515c194573a00000600000000000000a00001800009a43b2691940000000300000000a00001800000000e9a2e3a6c280090000280000602400dcb2d08068b5b33db2c664e2d
private def o71q1x34 : List Note := unpackNotes 46 587 86 86 584 582 0x2d01373cbcdcf390120100117808008008008008598000062d40000500000c010010011cd797c54e5f160800bc000000c0000000000500000c000391456e6515ce800bc00000000300000000500000c0001111268fdc9a46502200480000a00001809012a257d40c24f305300910a8374b66d24e55
private def o71q1x35 : List Note := unpackNotes 46 587 86 86 584 582 0xa404f372f3cdcd4168040040045e0200200200200200200216e17200000dcd99b9e466e79e80005e0000000000c00000500000c0003917c52e5f16080005e00000000000a00001800000c0029093ce9d4a2b9d01298cb2cb4603200480000a000018090144afa848e94fc53b3f54e81
private def o71q1x36 : List Note := unpackNotes 46 587 87 86 584 582 0x1680a30bbe4617a4108042dc000032fb90000140000180200200200200200200200200239b33cdc8c79b9c800bc000000000000001800000a00000dc8dcf131b9e7a002f00000000000028000030000745f1298be2c100a257d44c24f30530090cb2cb3e00000c0c81121e9b9b605520eb9
private def o71q1x37 : List Note := unpackNotes 46 587 87 86 584 582 0x290150554ca0aae811008008008bc042dc2e400000c010010010010010011cd9a30ba64617b40000003000001400001af00000000000e479b878f37390000bc00001800000000000001400001a509373b3c6e79e809026120090144afa8093cc14c024d2da4edb66467cef9
private def o71q1x38 : List Note := unpackNotes 47 587 87 87 584 581 0x253fbeca7f828110080080080080080080000300200216e1720000140000180200216650551ca0ab08000000300000000014000018000000008c2e19185ed00000000500000600000180000000001d3878d91e6e72ba3d7d18004802402895f50123cc14c0245ac1ace6d2e18f2d
private def o71q1x39 : List Note := unpackNotes 47 587 87 87 584 582 0xb404d04799a08fd0040045e0200200200200200217600000c5e800005000006008008e6dca7f7794ff09001780000000600000000001400001800e45054dca0ab0800bc000000002800003000000c0000002222d8a8a48c2f481123d7d18004802402895f50123cc14c0244aecf3f74c9b4f55
private def o71q1x40 : List Note := unpackNotes 47 587 87 87 584 582 0x14809b248736491a0a4020020022f010010010010010010010010bb1c8d04739a08fd0000bc000000000006000001400001800e453fb7ca7f8480005e0000000000002800003000000c05229020a505584091e60a6012b8aae4a050000060548f5f46001200901a43790517d8ca8f85
private def o71q1x41 : List Note := unpackNotes 48 587 88 87 584 582 0xa404ebb5d8ebb628190080085d8bef4000006008008008008008008008008e6dcd923d8d924880005e00000000001c8d04698d047e800000030178000000000000a000006002514fe9b14ff091ac5613a0ec561360172895f50123cc14c0242ab9281400000c0a91ebe8c44873d156c79756fb9
private def o71q1x42 : List Note := unpackNotes 50 587 88 87 584 582 0x2d013d5b763d5b8a034020022f010010010010bf0000063040000280000180200200200239bb3aed5e3aed92002f000003000000a0000060000000000e46c919c6c9244005e0000000180000000029095b4e2a3411fa0248f5f4636062b09d0c5613600512bea228b65e216a9c6861aa4a21200000604b42cd62d216d8ff5
private def o71q1x43 : List Note := unpackNotes 50 588 88 87 584 582 0xa4053633993633c8188040040045e0200200200200200218e19200000300473867ab6bc7ab7240002f0000000006000001400000c00001c8ebb4f8ebb6480005e00000a0000060000000000180003501be7f1b249114944148c452038180448f5f4600c5613a18ac26c00a257d422d97886968fc609be36a9821
private def o71q1x44 : List Note := unpackNotes 50 588 88 87 584 582 0x1480b060a73060b102163864800000c0117808008008008008008008008008e70d3633393633e80005e0000000000000030391ead9f1eadc90000bc0000000001400000c0000168ebb2d8ebb64802895f508b65e246a9c67e000006292882811480e0601123d7d18031584e8a96b09a71d95b39855
private def o71q1x45 : List Note := unpackNotes 50 588 88 87 584 582 0x5a02cfc5bccfc5e4054020022f010010c70000063240000280000180200200200200200239c360c13660c16a00000180000050000035e000000000000e49b194c9b19f4005e0000060000000000000028000018168f56ad8f56e48062b09d2362b09b002895f508b65e21538d0c292884800001822901c0c022896e2161df6d1fd889
private def o71q1x46 : List Note := unpackNotes 51 588 89 87 584 580 0x2d7312c6b98aa02a0100100100100100000600400431c32400002800000c010010010c367e2c633f17d000000c00000000002800000c00000000c1822c60c16a0000001400000600000180000000000013630789b19f4031584e862b09b002895f508b65e21538d0c292882921315c7d4012613a5e3cc0000060122df2695b157fc18bd
private def o71q1x47 : List Note := unpackNotes 51 588 89 88 584 579 0x4e6a03c73503202a0100100100100100000300200219619a00000a00000300400400431cd730fc6b98b2000000c000000000000002800000c000033f15319f8be800000000c000000005000001800000000c1811c60c16a00c561420000030c56136002895f5045b2f1054e34305251050128ae3ea00904b4bc7b802463182c9b3c46398f1
private def o71q1x48 : List Note := unpackNotes 51 588 89 88 584 579 0x4ff509c7fa86202a0100100100100100000300200219619a00000a00000300400400431ce6a00c73503a000000c000000000000002800000c000035cc2f1ae62c800000000c000000000000a00000300000cfc43c67e2fa00c5613a0c56136002895f5045b2f5000001854e34305251050128ae3ea00904b4bc7b80246337139b6ca6e9925
private def o71q1x49 : List Note := unpackNotes 52 588 89 87 584 582 0x5a0307f80c83fc1a01201001178080080080080086580000319a000014000006008008008e71dfea0d8ff50d4005e000000300000000000a0000030000e4e69fcc73503a002f000000000600000000500000180006af6b96235cc590274bc7b8026747afa30062b09d0c5613600512bea116cbd40000062a71a185251050d7cfa5d0131112a03a09861959
private def o71q1x50 : List Note := unpackNotes 52 588 89 88 584 582 0xb40536959c9b4ada0620100117808008008008008008008008678000018d1000005000001b9cb41fdf720ff08800bc00000000006000000050000018000723fd40b1fea1a800bc000000000000060001a881082c73503a14944141f3e974ac6f10ce025a5e3dc01223d7d18018ac27418ac25c00000600512bea08b65e2226b35ac73d664b598d
private def o71q1x51 : List Note := unpackNotes 52 588 90 88 584 582 0x29015557471555d440859e1a2000000c0117808008008008008008008008008e72d36956c4da5710000bc00000000000000c00000140000037241fde7107f8440002f00000000000140000030000d47fa78e1fea1a80144afa822d978959538d0c14944141f3e9740de219c04b4bc79800000601223d7d18018ac27454d70876e6100ccd9c1
private def o71q1x52 : List Note := unpackNotes 52 588 90 88 584 582 0x1480aecc078bb303202201001001178086786880000030040040040040040047396aaae762aabaa80000000302f00000000000e49b4a8e26d2b880005e000003000000000000000a000001b502d900883fc2211ebe8c00c5613a5662b09b00144afa822d97882a71a1829288480000061f3e9740de219c54e645a6864fe0fd9f9
private def o71q1x53 : List Note := unpackNotes 54 588 90 88 584 582 0x2d01666e7f199ba240100117808008008008008008678000018d1000005000000c010011ce5aecc018bb303a002f000000006000000a00000180000000e4aaae562aabaa800000028000006bc00000000006000000394d860089b4ae20de219c2528a34bdfc370608f5f460062b09d062b09b00144afa822d97882a71a182928848000006345793ad8441fe1101504845982c64fe0f9a15
private def o71q1x54 : List Note := unpackNotes 55 588 90 89 584 582 0xa404d3062e34c18e8148040040045e020020020020020020020021ae39199b9cc666e890000bc00000000000180000014000003001c8bb2fe62ecc0e80005e00000000a00000180000000000180e42cc0ef1555d54116cbc40a9c67e0000018292882978f9f4ba037886704a514683f86e0c08f5f460031584e818ac26c02a4b44faa513695c409414cb72808a8513b8691df05a35
private def o71q1x55 : List Note := unpackNotes 55 588 90 89 584 582 0x2d013995eb8e657c203a0100117ed800000c6e800001400000300400400400400400400400473ae69830b1a60c84005e00000000000000000ce4666e5b199ba24000000c05e000000000000005000000c0072028c768bb303a0c5613602f0a257d408b65e2054e343029288480000060f9f4ba037886704a514683f86e0c08f5f46011319ea4628aaaea20620a65b94068e75546df8475a5d
private def o71q1x56 : List Note := unpackNotes 59 588 90 89 584 580 0x13cfc0f8f3f05203a010010010000018010010db0dd00000280000060080080080080086b9ccaf3c732be50000000000a0000018000000000000003034c1798d306420000006000000000000000077afe333744831584d800512bea045b2f102a71a1814944140f9f4ba037886704a514683f86dfc000003047afa301a13b5a1891766074024413e1f70464127cc600000180c8848462054012e3a80a180a65b9406979d8a734dbc5a91
private def o71q1x57 : List Note := unpackNotes 60 588 90 88 584 582 0x29017d7a9b1f5ea94034020020022f010010eb0ed0000006008008008008008e79de7e04c79f82d000000001978000000002800000600000072732bbb1ccaf940002f0000028000006000000c000000001cb7121d46983211fc370608f5f4602f31584e831584d800a257d4116cbc41538d0c14944141f3e9740de219c8427c028e4666e890091d4050c0a65b944c255c0aa401209f0fb8a8a972502800000602a78de219c447511d9a79273ddac5
private def o71q1x58 : List Note := unpackNotes 60 588 90 89 584 582 0x2d014816a39205a9a06a010011780800800800800800800877800000c78800001400000300473d67d7a8f1f5eaa4005e000000000300000028000006000000723cfc018f3f05a002f0000000000140000030000003000003901dd33c732be507cfa5d01bc43397929451a0fe1b7f000000c11ebe8c0062b09d031584d800512bea045b2f102a71a19284eaae3b469832100906f10ce2e121188150048750143014cb728092b8154802409f0fb8696993db37f8e261b05
private def o71q1x59 : List Note := unpackNotes 61 588 91 89 584 579 0x1deadc58715b8b1a06af100000280000030040040040040040040040040040000060040043ad205a6e240b54400000000000060000000000050000006007d7a7f0faf552000000000000028000003000000300000007208b879f82d07cfa5d01bc43382528a341fc3706047afa30018ac284000001831584d800512bea045b2f102a71a1809d088148732be500906f10ce024231032000000c0243a80a180a65b940495c0aa401204f87dc11f93c21290cb7acc626581b35
private def o71q1x60 : List Note := unpackNotes 64 588 91 90 584 582 0x3ccb701b316e037206af500000140000018020020020020020020020020020000018010010ef2b715dc56e2c880000014000001800000000000c00000000240b49c4816a8800000000000000180000000028000003000470e4c3ebd5481f3e974037886702528a340fe1b83011ebe8c003158508000003031584d8002895f50116cbc4054e343254aebc321e7e0b4f8bd1a3700de219c745aeb268b8a44e3701d4050c02996e51121a0a7a000000c58b6028f004f87dc08fc9e105a2ea298cd59161b69
private def o71q1x61 : List Note := unpackNotes 66 588 91 90 585 579 0x3fcbbc283177851206a80800000a000000c0080040020010008004002001000800000600200107d96e03462dc06f4000000a000000c0000000000060000000015b8ace2b71644000000a000000c00000000000001800000048ec76240b5440f9f4ba01bc4338129451a07f0dc1808f5f460018ac274062b09b000512bea022d97a800000302a71a184a7b73a1f5eaa417a346e01bc433816bac9a052271b80ea0286014cb72821a0a7a000000c16c051e009f0fb811f93c203e7d2e8400a4a7846211af42d4f8989b95
private def o71q1x62 : List Note := unpackNotes 68 588 91 90 585 579 0x8398b162e3162c740d509000001400000180100080040020010008004002001000000c0040021032ef09cc5de14680000014000001800000000000c000000002dc064c5b80de8000001400000180000000000000300000010839ec56e2c881f3e98400000180de219c094a28d03f86e0c047afa3000c5613a031584d8002895f50116cbc4054e3430904a3d44816a882f468dc037886702d759340a44e3701d4050c02996e5043414e40b6028f004f87dc08fc9e101f3e9840000018005253c0246546250faf55201241bc433845a1ed8a0d4f8985bbd
private def o71q1x63 : List Note := unpackNotes 71 588 91 89 585 582 0xb61eead23b1d5a48205288800001400000180117804002001000800400200100080040023985b162c2c62c5908000002800000302f000000000000030000725de1318bbc28d0000005000000605e000000000000000180e48e6b5716e037a08b65ea000000c1538d0cbc52510503e7d2e80de219c129451a0fe1b83023d7d1800c5613a062b09b01cbc2b7fa2b716441f3e984000001800a4a7978402d660bd1a3701bc43382d759341489c6e0750143014cb72843414e416c051e013e1f71904f061e644816a88048e0d31bc9780341bc43380690c82c401a08532dca02191f28a4dcd0429bd5
private def o71q1x64 : List Note := unpackNotes 75 588 91 89 585 581 0x5f8a1d63f143c40a401000846c23a00000500000060040020010008004002001000845dd5a45e3ab49140000014000001800000000000000300000c58af718b1642000000a000000c000000000000000006004996138bbc28d045b2f500000060a9c686052510503e7d2e80de219c129451a0fe1b83023d7d1800c5613a062b09b007607f445b80de83e7d308000003001494f0100b5982f468dc06f10ce0b5d64d052271b81d4050c0532dca10d053905b0147804f87dc02747deba2b71634026a2a5b8081013a824797a346e03788671a5aeb26810092ea438ea028602996e5025553a74e5d3179c09
private def o71q1x65 : List Note := unpackNotes 78 588 91 90 585 582 0x168051b9fc72373fa203a0080045f2b000000c4b4000005000000600400200100080040020010008e64e7e286f8fc50f500178000000280000030000000000000003391d5a42e3ab49140000001817800000000000390c5b42e3162c840c5612e000000c0bc144afa808b65e202a71a180a4a20a03e7d2e806f10ce04a514681fc3706023d7d180e506bcd48bbc28d05b01458000003009f0fb9788fc9e101f3e974001494f00805acc0bd1a3700de219c0b5d64d029138dc075014300a65b94d41348b6f48b701b90090409f0fb8082016b3230ff42b602a5b808009d41205e8d1b806f10ce05aeb268004975203a80a180532dca0528c2796f0af705c31
private def o71q1x66 : List Note := unpackNotes 82 588 91 89 585 582 0x2900c88e10c911c268068020010008bc0200109b84e4000000c0080040020010008e6671b9fbb2373faa00000000197800000a000000c0000000001c9f8a1963f143d40002f000001400000180000018000000003916be54475692287f0dbf8000003047afa30178c5613a062b09b000a257d408b65e2054e343029288281f3e97406f10ce729a9dec8c58b210a44e3300000060ea028602996e52f43414e416c051e013e1f7047e4f081f3e974002929e02016b305e8d1b80de219cd5ba0579177851a004975a000000c1d4050c0532dca11c09492f0e894fc027c3ee02016b303fd0ad8152dc04009d4120bd1a3701bc4338a88747e32a2dc06e409410690c82c401a086f10ce022059bcf0af705c31
private def o71q1x67 : List Note := unpackNotes 84 588 91 89 585 582 0x520197e0b392fc16d0310040020011780400200100080041347002549000000300239a1c88e0dc911c2880005e00000000006000000728dcfd591b9fd50000bc00000500000060000000000060000e4e2eae31f8a1ea0a4a20a07cfa5d01bc433979294522000000c3f86e0c08f5f460031584e818ac26c002895f5022d9789cb636ee23ab49140805abc00000185e8d1b80de219cbcb5d64d052271b81d4050c0532dca10d053905b0147804f87dc11f93c207cfa5d39350723462c590802750680000030bd1a3701bc4339796bac9a0024ba903a80a180a65b94238129203a253f009f0fb80805acc0ff42b642ac73168bbc28d0e0908cb25800000300906f10ce0b5d64d010e90734ec03a58ff42b61a116285bcfc1f8bdc65
private def o71q1x68 : List Note := unpackNotes 86 588 92 89 585 581 0x4d3e89e146289e15206aa88000014000000c0080040020010008004002004802000003134b97e0ab897e0b880480000000000000c0240048000005000000300911c138911c2880000000000000a000000600000003000010239c311b9fd5052510506043f280e68d440402d5e00000061fc3706047afa30018ac2740c5613600144afa8116cbc434071821f8a1ea0402d660bd1a3701bc43382d75944000000c29138dc0ea028602996e5086829c82d80a3c027c3ee08fc9e10684a28816cedd43ab4914013a834000000c2f468dc06f10ce0b5d64d00125d481d4050c0532dca11c094901d129f804f87dc0402d6607fa15b0a78ecc862c590b255c1f68000001a65e8d1b80de219c16bac9a3412182bc5004842996e502100b598103278343824e02e760090ff42b603b4e399987dbb45c99
private def o71q1x69 : List Note := unpackNotes 83 588 92 89 585 582 0x1bac8000000c054010008240200480235a9d13c25c513c2b403400000280000018158000001200240000019ca5f828e25f82e20120002f0000002400480000050000003039488df8c488e14400512bea045b2f12f1538d0c0a4a20a17953b503f943d80000018100b5983f86e0c08f5f460031584e9c929d26a2373faa027c3ee08fc9e10684a28978a9c67e00000060402d660bd1a3701bc43382d759341489c6e0750143014cb72843414e4e53f19750fc50f5013e1f70100b5981fe856cbc54b7050000003004ea0905e8d1b80de219c16bac9a0024ba903a80a180a65b9423812926a6b8c6287569228d2022d24000000c39e144fe07fa15b27152dc0415707d20bd1a3701bc43382d75934748d2d09171d4050c0532dca02016b31141c12943162c840834923d66000000601a0874790152025040e105987dbb45c99
private def o71q1x70 : List Note := unpackNotes 78 588 92 89 585 582 0x2c020000003025004634bb171778b17182806b6000002800000180a8004800906aa278418a2785680680000050000003560000018000000240048394bf040c4bf05c4024018ac274bc62b09b000a257d408b65e2054e3430292882849f4566a0090402d5e00000061fc370672145c128911c28814cb72843414e4bcb6028f009f0fb823f27841a128a2054e33f000000302016b305e8d1b80de219c16bac9a0a44e3739357aa0446e7f540a65b9423812925e1d129f804f87cc000000c0805acc0ff42b6054b701002750482f468dc06f10ce0b5d64d00125d49cb0035821f8a1ea0532dca02016b32f0327834101169200000061e144fe07fa15b02a5b8082ae0fa417a346e037886705aeb268234b42474131cc8090ead2410090cb329a307032783434123682a50048e3fd0ad848a96e0202093ca588802410de219c04326937bd9434661cd5
private def o71q1x71 : List Note := unpackNotes 70 588 92 89 582 582 0xb0000000c09418ac5c5b62c5c60a01ad800000a000000602a000000c01200241a841e33a289e15a01a0805abc000000c3f86e0cac47afa30018ac2740c561360091b923940121538d0ce4e47a9d12fc17100906f10ce0b5d64d052271b978ea028602996e5086829c82d80a3c027c3ee12b02f1880242a719f80000018100b599c83ec19e24470a206f10ce0b5d64d00125d4978ea028602996e50cbf34c82d80a2c000000c04f87dc0402d6607fa15b02a5b808013a824e48dd18d11b9fd5037886705aeb268234b424bc75013f000000302996e50100b5980327834101168a0f0a27f03fd0ad8152dc0415707d25a9c00e687e287a81bc43382d75934042016b3011e02104000000cf9692e5e0b329a30064f068c98042622644cf4581fe856c0a96e021a90a03e80ca3288ada2e18a1d01
private def o71q1x72 : List Note := unpackNotes 63 588 92 89 581 582 0x160000001812831525f3cc58b8c14035b0b92814000000c05423d7d1802400483571787b4513c2b4034100b578000001ab2f468dc06f10ce0b5d64d052271b81d4050c0532dca122b8154802409f0fb9ca43e6f225f82e2012152dc04009d4125e5e8d1b80de219c16bac9a0024ba903a80a180a65b9424e1e409004813e1f3000000302016b3390786034488e144152dc0415707d25e5e8d1b80de219c16bac9a08d2d0903a809f8000001814cb7280805acc0193c1a0808b45078513f9c99694d22373faa0a96e02121407d2f29fd5ac06f10c6000000616bac9a02016b303c041e82d25cbc166534600c9e0d060109882267a2c45757aa90fc50f5022a5b8080c4661d7e0000006022084dd47602d248f5b80341032783405a9dc699a2e18a1d09
private def o71q1x73 : List Note := unpackNotes 54 588 92 25 581 581 0x8819659e000000604a00000001a7ef942c5c60a01b52066274000000c0541d405080532dc805702a8009013e1f625a4c26a144f0ad00d1e31f8a00000060bd1a3601bc43302d7593000497500750142014cb720387902002404f87d8901f0f8c4bf05c4024152dc0015707d00bd1a3601bc43302d7593011a5a100750142014cb72125cdc6900244197c0800000183c289f818963d8488e1440a96e00121407c053fab500de219816bac9811ebaa403a809f00000030832f8302cca6880193c180c02130044cf450558af208dcfea8152dc0088661d7c000000c04409ba8e8d0f01078080dfd4e1c5994d1003278301804260080142d407a5001acb2a6991d35
private def o71q1x74 : List Note := unpackNotes 51 588 92 26 584 582 0x675e941abd7278d250352c1b2de4800000181280a65b9188e8d552162e30500d6c40cc4e800000180a80de21980b5d64c120e56b3401202996e46a61817f0513c2b40343c63f14000000d583fd0ad00a96e00090a03e0265ad9401bc433016bac9824060af100240532dc8e41f2de8097e0b8804830084c00899e8a5e0ff42b402a5b80024280f8053fab5006f10cc05aeb26090a9b9600090832f81000000302cca68968a878aa1223851030084c000142d4460ff42b402a5b8025121407c0202ccf9c040de21880000019f1065f06009ba8e8078083c0037f5380b329a2223c4d66046e7f54084821a840000000602a0868491eb600d0409ba8e8083c041e010906c8b240120831453eb2a6991d35
private def o71q1x75 : List Note := unpackNotes 44 588 92 26 581 582 0xca6080c77278d250352c02e611800000181280de219988e8d552162e30500d6c167e3e800000180a81fe8568054b700120232c9c01203788666a61817f0513c2b403420cbe04000000c0b329a2560193c18060109801133d1403fd0ad00a96e00241e52c4002406f10cce4497bf8097e0b880481e020f000dfd4e02cca68978064f0601804260000a16a00ff42b402a5b800910ad8ac00901bc431000000304197c19088eb486122385101e020f0483e7208030b329a2260193c186430084c00a409978c0000003009040302d289852ce5d150447ff4021487af03c4c770888f4adcb8cc460961d69
private def o71q1x76 : List Note := unpackNotes 39 588 92 26 581 582 0x65304063b93c69281a96017308c000000c0940a96e00c4515acf0b17182806b60b3f1f4000000c0540193c180601098091093fe600902a5b803527fcc90289e15a01a1065f020000006ac09ba8e8078083c046261f01d9bf6e003278300c02130120fcbd0c012054b7006a322b4204bf05c40241a0ff100af0f192b026ea3a01e020f0118987c053b783800c9e0c030084c00132f1400900605a30000003029672e888c4699e12238510290057a940120813751d01078083c0310435080000000c0541480eec2a0090429672e80867abd8c460961d69
private def o71q1x77 : List Note := unpackNotes 34 588 92 26 581 582 0x32982031dc9e34940d4b03c80ac000000604a00c9e0c6228ad67858b8c14035b021a840000000602a026ea3a01e020f04860937900480327831a93fe648144f0ad00d00605a30000003029672e958223ffa01a0ff100af0f19004dd47403c041e0903645920090064f062520cfb4c25f82e2012684e7ba0070abe36a029672e8b8223ffa1d0d07f882e1a679a4013751d00f010784416d2020024100c9e100000006040302d280885105e12238510290534f0c01a0d41c6f04c46095dd8d
private def o71q1x78 : List Note := unpackNotes 30 588 92 26 580 581 0x350d880bb93c69281ac413982c800000181280327830261da382c5c60a01b50fac6ba000000602a026ea3a01e020f003645920090064f0612661a590513c2b403428fe5bc000000c0a59cba0111ffd00d07f88034cf348026ea3a01e020f005b48080090064f06121e118a04bf05c40252139ee80081081050614b39740223ffa021a0ff100820d79b0204dd474083c041e03a30250b80000018088748cab9ed6841add9d
private def o71q1x79 : List Note := unpackNotes 27 588 92 26 580 582 0x19436202ee4f1a4a06a580d6c350000003025013751d31261da382c5c60a01ad82445f90000003015052ce5d0088ffe82400af52802404dd474e4cc34b20a2785680682035ad20000000c18ab15b12303a328a0273dd00021020a029672e80447ff41211da0a0012026ea3a1a3458e304bf05c4024101e44c003211fb118024103a328a02139ee800641a889500482088ffe80642c6186d6841a9dad
private def o71q1x80 : List Note := unpackNotes 23 588 92 26 580 582 0x19436202ee4f1a4a06a580d6c3500000030250223ffa311f670082c5c60a01ad82445f9000000301501d19450139ee802431a7b18024088ffe8a4b15a260a2785680682035ad20000000cd8756099003c8980645d72f7098dedc110074651404e7ba0006a22540120447ff434bc8fc812fc1710150407913000c80f6ec800d06418ec68d6841a9db1
private def o71q1x81 : List Note := unpackNotes 19 588 92 26 581 582 0x3286c405dc9e34940d4b063da14000000604a03a328a623ece01058b8c14035b0e6b534000000602a0eac132007913004823f62300480e8ca28e962b44c144f0ad00d05217d5a100000018048212493cc043dc657008473b7d0b0eac132007913004824d0aa00486074651444ec55f4e980319dd5
private def o71q1x82 : List Note := unpackNotes 18 588 92 25 580 69 0x35d249497278d25035882db386000000604a507465142aa776402c5c60a01b106b5df8000000c054a3ab04c8503c89802849a154009283a328a166933180289e15202a12493cc0f7195c0018b5003ab04c803c898006919f000903a328a093d2d8e980319dd5
private def o71q1x83 : List Note := unpackNotes 17 588 92 25 580 70 0x32e924a4b93c69281a960b6ce180000018128a07913014a4efef42c5c60a01ad835aefc000000602a289249e60a3dc657048e7aa92009140f22600d5266300513c2a405411a2ad090dc6fa802424927981ee32b80c831f600901e44c00679732e980319dd5
private def o71q1x84 : List Note := unpackNotes 14 588 92 25 581 70 0x197492525c9e34940d4b105b640000000c094512493cc95277f7a162e30500d24a8b0f400000030156c7eb7150508d1568141b8df50048a24927988c6c0e508289e15204a08d1568017a34e00909249e60679732e980319dd5
private def o71q1x85 : List Note := unpackNotes 11 588 92 25 580 69 0xcba49292e4f1a4a06ab105b640000000c094a11a2ad192ec54b058b8c14034a54587a000000180a8124cc70379bc10f34fa9ac012508d15686ec2defa0513c2a40c521e723ee980319dd9
private def o71q1x86 : List Note := unpackNotes 10 588 92 25 580 69 0x1ae1467db93c69281ac431b142000000302528468ab425580c0a162e30500d017742c000000602a049331c0de6f040cc42e1d0049423455a131a31d8fdcf3c1e09
private def o71q1x87 : List Note := unpackNotes 9 588 92 25 580 69 0x3535526b7278d2503588b7129a000000604a508d15682cd8f188058b8c0408409266381bcde0806de71a0090468ab408cf748fdcf3c1e09
private def o71q1x88 : List Note := unpackNotes 9 588 92 25 579 69 0xaa6aa4d6e4f1a4a06ab097dcac000000c094a092663917c59e7858b8c04084352e1180e69580002c2d6009024998e08cf748fdcf3c1e09
private def o71q1x89 : List Note := unpackNotes 8 588 92 25 580 69 0x2a9aa935b93c69281aac25f72b000000302528734ac035a57576162e30102103cd3f624275c6600d0734ac00410520fdcf3c1e09
private def o71q1x90 : List Note := unpackNotes 7 588 92 25 580 69 0x114d549adc9e34940d4e190c180000001812941e69fb1b3df1ad6162e3010250275c6600d03cd3f60410520fdcf3c1e09
private def o71q1x91 : List Note := unpackNotes 5 64 64 25 580 581 0x32618b6a8e67c6c90d1c402365011203cd3f6000477c6b5817178e00483a0eecf03fb9f3e00e8c
private def o71q1x92 : List Note := unpackNotes 4 588 64 25 580 3 0x8618b6a8e67c6c901a91008d940409528c571c001289723c44ffd6e0e3d
private def o71q1x93 : List Note := unpackNotes 4 588 64 24 579 68 0x9618b6a8e67c6c901a816429c0204a7d736d00089723c44ffd6e0e3d
private def o71q1x94 : List Note := unpackNotes 4 588 64 24 579 68 0xd26f1f98e67c6c901a8d423260204a7d736d00089723c44ffd6e0e3d
private def o71q1x95 : List Note := unpackNotes 4 588 64 24 579 68 0x926f1f98e67c6c901a8cf36400204a149d1300089723c44ffd6e0e3d
private def o71q1x96 : List Note := unpackNotes 4 588 64 24 579 68 0xd140c698e67c6c901a883a0000204a149d1300089723c44ffd6e0e3d
private def o71q1x97 : List Note := unpackNotes 4 588 64 24 579 68 0xd3e00140e67c6c901a8c491f60204a149d1300089723c44ffd6e0e3d
private def o71q1x98 : List Note := unpackNotes 4 588 64 24 579 68 0x93e00140e67c6c901a81cfb9a0204a15488380089723c44ffd6e0e3d
private def o71q1x99 : List Note := unpackNotes 3 64 349 23 580 67 0x57c0028393c6928d039f734249bdc26913fd6c10ea0
private def o71q1x100 : List Note := unpackNotes 2 11 28 23 580 2 0x13e00141c9e34901a26831b344ff5af732
private def o71q1x101 : List Note := unpackNotes 2 11 28 24 579 2 0x950cb9c7278d2406811fee044ff5af732
private def o71q1x102 : List Note := unpackNotes 1 11 28 24 3 579 0x26631c7619d8f874c
private def o71q1x103 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874c
private def o71q1x104 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874c
private def o71q1x105 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874c
private def o71q1x106 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874c
private def o71q1x107 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874c
private def o71q1x108 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874c
private def o71q1x109 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874c
private def o71q1x110 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874c
private def o71q1x111 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874c
private def o71q1x112 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874c
private def o71q1x113 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874c
private def o71q1x114 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874c
private def o71q1x115 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874c
private def o71q1x116 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874c
private def o71q1x117 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874c
private def o71q1x118 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874c
private def o71q1x119 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874c
private def o71q1x120 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874c
private def o71q1x121 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874c
private def o71q1x122 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874c
private def o71q1x123 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874c
private def o71q1x124 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874c
private def o71q1x125 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874c
private def o71q1x126 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874c
private def o71q1x127 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874c
private def o71q1x128 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874c
private def o71q1x129 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874c
private def o71q1x130 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874c
private def o71q1x131 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874c
def plan71q1 : List Round := [(10,o71q1x0),(61,o71q1x1),(119,o71q1x2),(348,o71q1x3),(543,o71q1x4),(1166,o71q1x5),(2947,o71q1x6),(3848,o71q1x7),(7809,o71q1x8),(11774,o71q1x9),(14245,o71q1x10),(20332,o71q1x11),(32877,o71q1x12),(50489,o71q1x13),(57691,o71q1x14),(83963,o71q1x15),(105882,o71q1x16),(118326,o71q1x17),(162292,o71q1x18),(197743,o71q1x19),(261426,o71q1x20),(368872,o71q1x21),(433585,o71q1x22),(468962,o71q1x23),(546165,o71q1x24),(588159,o71q1x25),(679364,o71q1x26),(1083936,o71q1x27),(1227083,o71q1x28),(1467814,o71q1x29),(1555421,o71q1x30),(2053685,o71q1x31),(2166190,o71q1x32),(2531555,o71q1x33),(2941299,o71q1x34),(3240818,o71q1x35),(3732271,o71q1x36),(4277607,o71q1x37),(4472013,o71q1x38),(5545264,o71q1x39),(5781200,o71q1x40),(6275577,o71q1x41),(6534330,o71q1x42),(8258831,o71q1x43),(10304056,o71q1x44),(11063491,o71q1x45),(11458577,o71q1x46),(12280398,o71q1x47),(13595036,o71q1x48),(14055844,o71q1x49),(16538025,o71q1x50),(18176960,o71q1x51),(19934794,o71q1x52),(21817143,o71q1x53),(22473252,o71q1x54),(24530581,o71q1x55),(25978498,o71q1x56),(26726033,o71q1x57),(30708545,o71q1x58),(37011975,o71q1x59),(38978966,o71q1x60),(39991354,o71q1x61),(42075163,o71q1x62),(50015053,o71q1x63),(53741324,o71q1x64),(60409697,o71q1x65),(61814515,o71q1x66),(64697512,o71q1x67),(69209634,o71q1x68),(75588028,o71q1x69),(80653661,o71q1x70),(85969737,o71q1x71),(89656928,o71q1x72),(95408521,o71q1x73),(103502487,o71q1x74),(107737340,o71q1x75),(116595554,o71q1x76),(128423603,o71q1x77),(130893217,o71q1x78),(143779788,o71q1x79),(146467188,o71q1x80),(154755766,o71q1x81),(160473625,o71q1x82),(169345680,o71q1x83),(181741270,o71q1x84),(188188231,o71q1x85),(191475284,o71q1x86),(198178383,o71q1x87),(219346552,o71q1x88),(234371394,o71q1x89),(242166869,o71q1x90),(258339575,o71q1x91),(266723142,o71q1x92),(279679019,o71q1x93),(307000902,o71q1x94),(311742141,o71q1x95),(356925699,o71q1x96),(373025107,o71q1x97),(401060175,o71q1x98),(418622279,o71q1x99),(436754938,o71q1x100),(442928057,o71q1x101),(461840496,o71q1x102),(494699149,o71q1x103),(515237580,o71q1x104),(536408990,o71q1x105),(543609010,o71q1x106),(565644440,o71q1x107),(588343089,o71q1x108),(603850478,o71q1x109),(611718133,o71q1x110),(660550758,o71q1x111),(703429984,o71q1x112),(712250315,o71q1x113),(730139562,o71q1x114),(757602647,o71q1x115),(785833279,o71q1x116),(795416501,o71q1x117),(854769496,o71q1x118),(875272801,o71q1x119),(906716613,o71q1x120),(949950439,o71q1x121),(1006145595,o71q1x122),(1052867449,o71q1x123),(1113536148,o71q1x124),(1163928766,o71q1x125),(1202831123,o71q1x126),(1242700611,o71q1x127),(1269825410,o71q1x128),(1325404700,o71q1x129),(1368271485,o71q1x130),(1397421386,o71q1x131)]
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good6q1 : Segment.Describes 6 13 1330644130 1417710524 11 (result 6 13 plan6q1).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good71q1 : Segment.Describes 71 13 1330644130 1417710524 11 (result 71 13 plan71q1).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem value1 : ones 6697415 (unionWord (result 6 13 plan6q1).2 (result 71 13 plan71q1).2)=6655156 := by decide +kernel
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Split87
open Net Net.Local Finset
open scoped Classical
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem actual1 : ((range 6697415).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(1330644130+(13*i+1))+87))).card=6655156 := by
  calc
    _ = _ := Segment.class_count (M:=13) (L:=1330644130) (R:=1417710524) (t:=1) (j:=6) (k:=71) (r:=87) (len:=6697415)
      (by decide) (by decide) good6q1 good71q1 (by decide +kernel) (by intro i h;omega)
      (by decide) (by decide +kernel) (by decide)
    _ = _ := value1
end PrimeFourthUniversal.Cross.Split87
namespace PrimeFourthUniversal.Cross.Net.Local
private def o6q2x0 : List Note := unpackNotes 2 71 0 2 2 2 0x92e94
private def o6q2x1 : List Note := unpackNotes 15 582 69 68 68 68 0x95d5d01c1c865000000000001e9752a81
private def o6q2x2 : List Note := unpackNotes 27 582 70 70 582 70 0x3416e594504305040a08141028205ec0be8a18904245045e081411aee1b2000143000000001830500108ba8281
private def o6q2x3 : List Note := unpackNotes 37 582 71 71 583 582 0x52071ed6404008ac086b0636850601002090212023dce4d49a005e000000a0c48240002a226408060601418100401004010040100401005942ea08281
private def o6q2x4 : List Note := unpackNotes 43 582 72 72 584 582 0x29019fa935b0115008498184ca8281920118c7abb89a00560300028180024120f4293400bc0001800140c48240002a5919020180c0140c080200802008020080200802a105d410281
private def o6q2x5 : List Note := unpackNotes 44 582 72 73 584 582 0x1563124ea4d6c2a0006120281920c44771340005600140c0012018907a24949a0002f00003002818904800064951902008060180080200802008020080200ac20ba820281
private def o6q2x6 : List Note := unpackNotes 44 582 72 74 579 582 0x6220ea4d6c2a00120140c906200dc4d0001580028180024120067a214a4d00017800000c4824000325546408020180600200802008020080200802e14175040281
private def o6q2x7 : List Note := unpackNotes 44 582 72 75 579 581 0xeea4da854000028192003007ae268000000140c000180481a28a526800003000000140c904800049ba8c82010080281820100804020100804060061274175080281
private def o6q2x8 : List Note := unpackNotes 44 582 72 76 579 582 0xc4a935b0a800480140c90620f971340005600028180001848241e8da4a4d0000032f00000050312090000c9234640802018060020080200802008020080295d05d4100281
private def o6q2x9 : List Note := unpackNotes 44 582 72 76 579 582 0x188306a4d6c2a00120050324188c75c4d000158000a0600006120907a47d29340005e00000312090000ca5446408020180600200802008020080200802e2105d4100281
private def o6q2x10 : List Note := unpackNotes 44 582 72 77 579 582 0x310b96a4d6c2a00120028192000cc4435713400ac0000140c00120900067a4a0949a005e00000030002818904800054e151902018006000503020080200802008020080200a2320ba8200281
private def o6q2x11 : List Note := unpackNotes 44 582 72 77 579 581 0x603fda936a150000028192000c11f2e26800000005030003000481a702949a00006000000005032412000128848c820100800a0608040201008040201018006186d05d4200281
private def o6q2x12 : List Note := unpackNotes 44 582 72 78 579 581 0x181183526d42a00060000140c9006deb89a000030000005030000481a43e4a4d0000000000140c904800000624c2e8c8201008005030402010080402010080c00184f020ba8400281
private def o6q2x13 : List Note := unpackNotes 44 582 72 78 579 582 0xc46c2d49ad80032a001200140c906242d5c4d000019580000140c00120907a6134a4d00001978000000050312090000aa7711902018003000140c080200802008020080200802f2a41750400281
private def o6q2x14 : List Note := unpackNotes 44 582 72 79 579 582 0x31107da935b00032a0012000a0648311805713400ac0000c00120907a4ec25268017800000600000a062412000153c9d19020180018000503020080200802008020080200a2a882ea0800281
private def o6q2x15 : List Note := unpackNotes 44 582 72 79 579 582 0x3117cda935b0a8004806483127197134000560000503000480018907a791a5268000bc0000030000a0624120001945451902008060180080200802008020080200b27282ea0800281
private def o6q2x16 : List Note := unpackNotes 44 582 72 79 579 582 0xc49b76a4d6c2a0012000a0648313c41713400ac00000503000480018907a8a6a5268017800000030000a0624120001564d919020180018000503020080200802008020080200bf9e82ea0800281
private def o6q2x17 : List Note := unpackNotes 44 582 72 80 579 581 0x7813526d42a000032402276b89a0000000028180003000481a64c92934000018000000002819209000093f968c820100800140c100804020100804020300018471a82ea1000281
private def o6q2x18 : List Note := unpackNotes 44 582 72 80 579 581 0x225ad49b50a80006000005032403240b89a00000c0000005030000481a7f1d29340000000000140c90480000018947128c820100800140c100804020100804020300018618682ea1000281
private def o6q2x19 : List Note := unpackNotes 44 582 72 80 579 581 0x6449a936a00032a000000a064807ed57134000000005030000481a8e1129340000000000140c904800000189617e8c820100800140c10080402010080402030001876d482ea1000281
private def o6q2x20 : List Note := unpackNotes 44 582 72 81 579 582 0x311fa86a4d6c00032a0012000281920c48dcd71340000006560000140c00120907a6176949a00000032f00000002818904800064ed991902008060180080200802008020080200a74620ba82000281
private def o6q2x21 : List Note := unpackNotes 44 582 72 81 579 582 0x3123656a4d6c2a0000c012000281920c4c2a5713400ac00000140c0000c0120907a76c4949a005e00000003000028189048000553a25190201800060000503020080200802008020080200b76aa0ba82000281
private def o6q2x22 : List Note := unpackNotes 44 582 72 82 579 582 0x331184db526b61500090000a06480001988ed4171340005600000a06000904800019e93a1529340005e00000030000140c4824000326ed2464080201806002008020080200802008028247417504000281
private def o6q2x23 : List Note := unpackNotes 44 582 72 82 579 581 0x181da13526d42a000000281920000609ce6b89a000000000a0600003000481a6ece4a4d0000000c00000000a0648240002504868c82010080005030402010080402010080c000184674a0ba84000281
private def o6q2x24 : List Note := unpackNotes 44 582 72 82 579 582 0x3127323526b61500090000a06480001989baf171340005600000a06000001848241ea0901293400000032f0000000140c4824000328ce546408020180600200802008020080200802a41b417504000281
private def o6q2x25 : List Note := unpackNotes 44 582 72 82 579 581 0x1837573526d42a0000030000140c901045cb89a00000018000005030000481a8ce14a4d0000000c00000000a06482400025482e8c82010080005030402010080402010080c00018585d20ba84000281
private def o6q2x26 : List Note := unpackNotes 44 582 72 82 579 582 0xcc50440d49ad8540000c012000140c90628ccf5c4d002b00000028180000c0120907aa4144a4d0000019780000000050312090000aac2d9190201800030000140c080200802008020080200802cc21417504000281
private def o6q2x27 : List Note := unpackNotes 44 582 72 83 579 582 0x33123305a935b0a80048000281920000331290097134000560000050300000c0120907a585925268000bc000000300000a06241200019330791902008060180080200802008020080200a8b6482ea08000281
private def o6q2x28 : List Note := unpackNotes 44 582 72 83 579 581 0x60a3f46a4da85400006000000a0648058502e26800000000140c00003000481a660d25268000000300000000140c90480004a8b5c8c82010080002818201008040201008040600006170b6417508000281
private def o6q2x29 : List Note := unpackNotes 44 582 72 83 579 582 0x312c249a935b0a8004806483133021713400ac00000050300000c0120907aa2d5a52680000065e000000000a062412000155c2c91902018000180000503020080200802008020080200b721682ea08000281
private def o6q2x30 : List Note := unpackNotes 44 582 72 83 579 582 0x3132fe5a935b0a8004806483151665713400ac0000c00120907ab8572526801780000006000000a062412000156e4211902018000180000503020080200802008020080200ba6bc82ea08000281
private def o6q2x31 : List Note := unpackNotes 44 582 72 84 579 582 0x3128b14d49ad85400240324189709c5c4d002b0000000a060009000018907a6e411293400bc0000001800000140c48240002a74d6d19020180000c0000140c0802008020080200802008029a45905d410000281
private def o6q2x32 : List Note := unpackNotes 44 582 72 84 579 581 0x2e11cd49b50a80000c900dc792e26800000030000481a74d5d293400000180000000002819209000094d2248c8201008000140c1008040201008040203000018515ca82ea10000281
private def o6q2x33 : List Note := unpackNotes 44 582 72 84 579 581 0x371c8d49b5000019500000005032403a68ab89a000000c00000005030000481a9a439293400000000000140c9048000000189515c28c8201008000140c10080402010080402030000185f15c82ea10000281
private def o6q2x34 : List Note := unpackNotes 44 582 72 84 579 582 0xc4e99bb526b6000032a001200005032418a68fd5c4d000000656000000140c00120907aa2b75293400000197800000000140c48240002abe2a919020180000c0000140c080200802008020080200802dcf3105d410000281
private def o6q2x35 : List Note := unpackNotes 44 582 72 84 579 582 0x314d1ded49ad854000030048000140c9062a2b2d713400056000002818000030048241eaf8a64a4d00017800000030000050312090000cb73c946408020180600200802008020080200802f373105d410000281
private def o6q2x36 : List Note := unpackNotes 44 582 72 85 579 582 0x3128abd6a4d6c2a001201920c4be251713400ac000000140c0012000018907a6e78a949a005e000000003000002818904800054f372519020180000600000503020080200802008020080200a30bc20ba820000281
private def o6q2x37 : List Note := unpackNotes 44 582 72 85 579 582 0x312f8856a4d6c2a00120000281920c4dcec971340005600000140c0012090000067a79b8a949a0002f00000003000002818904800065185d51902008060180080200802008020080200a82aaa0ba820000281
private def o6q2x38 : List Note := unpackNotes 44 582 72 85 579 581 0xdce91a936a1500000002819200000c1e6d9ae268000000000503000003000481a8c2e2949a00000003000000000503241200012a0aa28c82010080000a06080402010080402010180000614ff0105d420000281
private def o6q2x39 : List Note := unpackNotes 44 582 72 85 579 582 0x313cda46a4d6c2a001201920c51857d713400ac000000140c00000c0120907aa0a9c949a00000065e00000000028189048000554fef119020180000600000503020080200802008020080200b411ea0ba820000281
private def o6q2x40 : List Note := unpackNotes 44 582 72 85 579 582 0x31461506a4d6c2a001200002819200000cc5414f171340005600000140c00000c0120907aa7f70949a0002f00000003000002818904800065a08e91902008060180080200802008020080200b649120ba820000281
private def o6q2x41 : List Note := unpackNotes 44 582 72 85 579 582 0x315052d6a4d6c2a001200002819200000cc54fe9971340005600000140c0012090000067ad046c949a0002f0000018904800065b247d1902008060180080200802008020080200baed7a0ba820000281
private def o6q2x42 : List Note := unpackNotes 44 582 72 85 579 582 0x3153f976a4d6c2a00120000281920c5a088d713400ac000000140c0012090000067ad9236949a005e000000003000002818904800055d76b119020180000600000503020080200802008020080200bd5b7a0ba820000281
private def o6q2x43 : List Note := unpackNotes 44 582 72 86 579 582 0x313410b3526b600000ca80048000050324189b2421713400056000000a060009048000019e9d76a129340005e0000000300000140c4824000327ab6c464080201806002008020080200802008029b19d4175040000281
private def o6q2x44 : List Note := unpackNotes 44 582 72 86 579 582 0xc4d91f6d49ad8000032a00120000140c906275d955c4d0001580000028180024120000067a7ab684a4d00017800000c4824000329b19a46408020180600200802008020080200802c182a4175040000281
private def o6q2x45 : List Note := unpackNotes 44 582 72 86 579 582 0x6275d876a4d6c2a00120000140c90627ab555c4d002b000000028180024120000067a9b1964a4d002f000000000c0000050312090000ab0609d19020180000300000140c080200802008020080200802cfc5c4175040000281
private def o6q2x46 : List Note := unpackNotes 44 582 72 86 579 581 0x3d5a3b526d42a000000028192000006136308b89a0000000000a06000003000481ac18234a4d000000180000000000a064824000259f8b08c820100800005030402010080402010080c0000186b98a20ba840000281
private def o6q2x47 : List Note := unpackNotes 44 582 72 86 579 581 0x184d8bb3526d42a000006000000140c90183022b89a0000003000000005030000481acfc544a4d000000000000140c90480000000625ae6208c820100800005030402010080402010080c00001873502a0ba840000281
private def o6q2x48 : List Note := unpackNotes 44 582 72 86 579 581 0x30600da936a00000ca80000000a06480cfc425c4d00000000005030000481ad730b4a4d000000000000140c90480000000625cd4028c820100800005030402010080402010080c0000187fa85a0ba840000281
private def o6q2x49 : List Note := unpackNotes 44 582 72 87 579 582 0x3133f0d5a935b0000032a001200000a06483135cbe9713400000032b0000000140c00120907a734fea526800000065e0000000000a062412000153fd41d190201800001800000503020080200802008020080200a0ff0282ea080000281
private def o6q2x50 : List Note := unpackNotes 44 582 72 87 579 582 0x3135cbb1a935b0000032a001200000a06483139a7ad713400ac0000c00120907a7fa81a52680178000000060000000a0624120001541fdf9190201800001800000503020080200802008020080200a6d2b482ea080000281
private def o6q2x51 : List Note := unpackNotes 44 582 72 87 579 582 0x3139a775a935b0a800480648313fd3c571340005600000050300048000018907a83fbd25268000bc00000003000000a062412000194da55d1902008060180080200802008020080200aaaba482ea080000281
private def o6q2x52 : List Note := unpackNotes 44 582 72 87 579 582 0xc4ff4e26a4d6c2a001200000a06483141fd9d71340005600000050300048240000067a9b4a9a5268000bc00000624120001955573d1902008060180080200802008020080200aecc0882ea080000281
private def o6q2x53 : List Note := unpackNotes 44 582 72 87 579 582 0xc507f596a4d6c2a001200000a0648314da501713400ac000000050300048240000067aaaae5a52680178000000003000000a062412000155d9805190201800001800000503020080200802008020080200b3374082ea080000281
private def o6q2x54 : List Note := unpackNotes 44 582 72 87 579 582 0x314da4cda935b0000032a001200000a0648315556e171340005600000050300048240000067abb2fea5268000bc00000003000000a06241200019666e751902008060180080200802008020080200b4c18c82ea080000281
private def o6q2x55 : List Note := unpackNotes 44 582 72 87 579 582 0xc5555aa6a4d6c2a001200000a0648315d97a9713400ac000000050300048000018907accdcca52680178000000003000000a0624120001569830d190201800001800000503020080200802008020080200b995ec82ea080000281
private def o6q2x56 : List Note := unpackNotes 44 582 72 87 579 581 0x1765dc6a4da85400006480ccdc3ae268000000000140c000003000481ad305fa526800000060000000000140c90480004b995e48c82010080000281820100804020100804060000061e7e094175080000281
private def o6q2x57 : List Note := unpackNotes 44 582 72 87 579 582 0x31666de1a935b0a80048000028192000003316982b5713400056000000503000000c0120907ae6577a5268000000032f000000000a0624120001979f8151902008060180080200802008020080200bebd4e82ea080000281
private def o6q2x58 : List Note := unpackNotes 45 582 90 90 584 582 0x5d7cb0282f2c0a0cca0c434c13c80001526b6150009000000324188732b7500001c4d002b000000002800000600000030048241e879f80500000a4d002f0000000000c0000005000000c48240002a1f5ea4400001902018000003000000140000030200802008020080200802008902d49000001750400000281
private def o6q2x59 : List Note := unpackNotes 45 582 90 90 579 581 0x8a58141b960506650039959e80001526d42a00000060000000140000032400f3ef7a0000389a00000000000a0000018000000c00120687d7a8100000a4d00000001800000000000a0000019209000091205a7200000c8201008000005000000c10080402010080402030000006056e2c4800000ba8400000281
private def o6q2x60 : List Note := unpackNotes 45 582 90 90 579 581 0x8a58141b96050665003cfbc280001526d42a00000060000000140000032400faf4720000389a000000030000000005000000c00012068902d2900000a4d00000000000001400000324120000000018915b8af200000c8201008000005000000c1008040201008040203000000605b80da800000ba8400000281
private def o6q2x61 : List Note := unpackNotes 45 582 90 90 579 581 0x452c0a0dcb028332801f5e8040000a936a000000ca800000000a0000019200902ce100001c4d000000000005000000c00012068adc56500000a4d00000000000001400000324120000000018916e034a00000c8201008000005000000c1008040201008040203000000605de142800000ba8400000281
private def o6q2x62 : List Note := unpackNotes 45 582 90 90 579 581 0x22960506e58141994012059520000549b50a800000000a0000019200adc51d00001c4d000000000005000000c00012068b7019100000a4d00000000000001400000324120000000018917784ea00000c8201008000005000000c10080402010080402030000006062c58c800000ba8400000281
private def o6q2x63 : List Note := unpackNotes 45 582 90 90 579 582 0x2d2c0a0dcb02833283115b89d20000549ad80000032a0012000001400000324188b7014d00001c4d0000000195800000001400000300048241e8bbc26500000a4d0000000197800000000005000000c48240002a3162c2400001902018000003000000140000030200802008020080200802008ead239000001750400000281
private def o6q2x64 : List Note := unpackNotes 45 582 90 90 579 581 0x8a58141b96050665005b808a80001526d4000001950000000014000003240177843a0000389a000000030000000005000000c00012068c58af900000a4d00000001800000000000a0000019209000091d5a45200000c8201008000005000000c1008040201008040203000000607e2876800000ba8400000281
private def o6q2x65 : List Note := unpackNotes 45 582 90 90 579 582 0xb4b028372c0a0cca0c45de0f280001526b6000000ca80048000005000000c90623162ac40000713400ac00000000300048241e8ead21d00000a4d0000000197800000000005000000c48240002a3f14374000019020180000030000001400000302008020080200802008020091b9fc9000001750400000281
private def o6q2x66 : List Note := unpackNotes 45 582 90 90 579 582 0x2d2c0a0dcb02833283118b14f20000549ad8540024000000c90623ab475400007134000560000000a0000018000000c0120907a3f14334000029340005e0000000030000001400000312090000c91b9fbd00000640802018000001800802008020080200802009223845000001750400000281
private def o6q2x67 : List Note := unpackNotes 45 582 90 90 579 582 0x2d2c0a0bcb0283328311d5a3320000549ad8540024000002800000648000001988fc508500001c4d0001580000002800000600090480000019e91b9fad00000a4d000178000000000312090000c9223839000006408020180000018008020080200802008020092fc169000001750400000281
private def o6q2x68 : List Note := unpackNotes 45 582 90 90 579 581 0x114b0282f2c0a0cca000000607e282680001526d42a00000000280000064800000182373eca0000389a00000000000a00000180000000601206922382900000a4d000000000c0000000000a00000192090000925f82b200000c8201008000005000000c100804020100804020300000060a27852800000ba8400000281
private def o6q2x69 : List Note := unpackNotes 45 582 90 90 579 582 0x5a58141b9605066506246e7ca40000a935b0a80048000005000000c9062488df7400007134000560000000a000001800000006120907a4bf0534000029340000000032f0000000001400000312090000c944f0950000064080201800000180080200802008020080200962e2f9000001750400000281
private def o6q2x70 : List Note := unpackNotes 45 582 90 90 579 582 0x2d2c0a0dcb0283328312446f4a0000549ad85400240000028000006480000019892fc10500001c4d002b000000002800000600000030048241e944f08500000a4d002f0000000000c0000005000000c48240002a58b8bb4000019020180000030000001400000302008020080200802008020097aab79000001750400000281
private def o6q2x71 : List Note := unpackNotes 45 582 90 90 579 582 0xb4b028372c0a0cca0c497e06480001526b6150009000000a00000192000000662513c0f400007134000560000000a000001800241200000067a58b8b74000029340005e0000000030000001400000312090000c97aab6d0000064080201800000180080200802008020080200993a0fd000001750400000281
private def o6q2x72 : List Note := unpackNotes 45 582 90 90 579 582 0x16960505e5814199418944f00100002a4d6c2a001200000140000032418962e29100001c4d002b000000002800000600090000006241e97aab5d00000a4d002f0000000000c0000005000000c48240002a64e83c400001902018000003000000140000030200802008020080200802009a4f0b5000001750400000281
private def o6q2x73 : List Note := unpackNotes 45 582 90 90 579 581 0x22960505e5814199402c5c4b20000549b50a80000000032402f5562a0000389a00000000000a0000018000000c001206993a0e100000a4d00000001800000000000a000001920900009349e14a00000c8201008000005000000c100804020100804020300000060dff8d8800000ba8400000281
private def o6q2x74 : List Note := unpackNotes 45 582 90 90 579 582 0x2d2c0a0bcb0283328312f555b20000549ad8540024000000c906264e82640000713400ac00000000300048241e9a4f09900000a4d0000000197800000000005000000c48240002a6ffc68400001902018000003000000140000030200802008020080200802009e5f201000001750400000281
private def o6q2x75 : List Note := unpackNotes 45 582 90 90 579 582 0x2d2c0a0bcb02833283132740ba0000549ad8540024000000c9062693c14400007134000560000000a0000018000000c0120907a6ffc644000029340005e0000000030000001400000312090000c9e5f1f500000640802018000001800802008020080200802009f9d3f9000001750400000281
private def o6q2x76 : List Note := unpackNotes 45 582 90 90 579 582 0xb4b0282f2c0a0cca0c4d2780a80001526b6150009000000324189bff14900001c4d002b000000002800000600090000006241e9e5f1e500000a4d002f0000000000c0000005000000c48240002a7e74fb40000190201800000300000014000003020080200802008020080200a236add000001750400000281
private def o6q2x77 : List Note := unpackNotes 45 582 90 90 579 582 0x5a581417960506650626ffc4340000a935b0a80048000005000000c9062797c66400007134000560000000a000001800241200000067a7e74f74000029340005e0000000030000001400000312090000ca236ad10000064080201800000180080200802008020080200a5af345000001750400000281
private def o6q2x78 : List Note := unpackNotes 45 582 90 90 579 581 0x8a5814179605066500f2f8b080001526d42a00000000280000064800000183f3a72a0000389a00000000000a0000018000000c001206a236ac100000a4d000000000c0000000000a0000019209000094b5e66a00000c8201008000005000000c1008040201008040203000000613345c8800000ba8400000281
private def o6q2x79 : List Note := unpackNotes 45 582 90 90 579 582 0xb4b028372c0a0cca0c4fce9ac80001526b6150009000000a0000019200000066288da9e400007134000560000000a000001800000006120907a96bcca4000029340000000032f0000000001400000312090000ca668b810000064080201800000180080200802008020080200aa30c39000001750400000281
private def o6q2x80 : List Note := unpackNotes 45 582 90 90 579 582 0x2d2c0a0bcb028332831446d47a0000549ad854002400000280000064800000198a5af2e100001c4d002b000000002800000600000030048241ea668b7100000a4d002f0000000000c0000005000000c48240002aa8c30b40000190201800000300000014000003020080200802008020080200aafaa45000001750400000281
private def o6q2x81 : List Note := unpackNotes 45 582 90 90 579 582 0xb4b028372c0a0cca0c52d795280001526b6150009000000a0000019200000066299a2ca400007134000560000000a000001800241200000067aa8c3074000029340005e0000000030000001400000312090000caafaa390000064080201800000180080200802008020080200ad69481000001750400000281
private def o6q2x82 : List Note := unpackNotes 45 582 90 90 579 581 0x114b0282f2c0a0cca0000006133457880001526d42a000000002800000648000001854617aa0000389a00000000000a0000018000000c001206aafaa2900000a4d000000000c0000000000a0000019209000095ad28e200000c8201008000005000000c10080402010080402030000006178b678800000ba8400000281
private def o6q2x83 : List Note := unpackNotes 45 582 90 90 579 582 0xb4b0282f2c0a0cca0c55185cc80001526b615000900000032418aafa9e100001c4d002b000000002800000600000030048241ead6946500000a4d0000000197800000000005000000c48240002abc5b3840000190201800000300000014000003020080200802008020080200b1b1475000001750400000281
private def o6q2x84 : List Note := unpackNotes 45 582 90 90 579 582 0xb4b0282f2c0a0cca0c557d4d280001526b6150009000000a00000192000000662b5a507400007134000560000000a0000018000000c0120907abc5b344000029340005e0000000030000001400000312090000cb1b14690000064080201800000180080200802008020080200b554701000001750400000281
private def o6q2x85 : List Note := unpackNotes 45 582 90 91 579 582 0x164b0282f2c0a0cca0c4b5a4f840000a935b0a80048000001920c4bc5b2240000713400ac0183a2520307448c000003000480000018907a63628b20000149a005e0129b73d02536e760000000c000000280000062412000154d82279000006408c16dc181800000180000005000000c08bb71b2808bb71b1808020081df7168081df71580802008026e71782000002ea0800000281
private def o6q2x86 : List Note := unpackNotes 44 582 90 91 580 581 0x224b028372c0a0cca0178b62880001526d42a000000000c900c6c50440000713400004a6dcf4094db9b80000060000001800240d4d8226900000a4d0c16dc18000000300176e36502edc6c600000000a00000192090000957cb8fd000006412092d4b02010000005000000c12c03fe9025807fce04021685f32041a34a8c08e4e43c811a0584f020e99a360c000000c4b82fa9100000175
private def o6q2x87 : List Note := unpackNotes 43 582 90 91 580 581 0x892c0a0dcb0283328063627b20000549b50a8000000c0000000140000032404d8222100001c4d0c16dc18000000300176e36502edc6be0000018000240d57cb8ed00000a4d10496a58000b00ffa41601ff38005a17ce800000648b07aea890d02c278074cd1b000000061b185614000019046aa8b1c086a5c23810734ac5000000c193983432242049331e04681613c0869aeaf8128c571d02290e3a6045ad06bc081e69fb8139bcdf900000175
private def o6q2x88 : List Note := unpackNotes 38 582 90 91 580 582 0x2c960505e581419940000006626aa8cca0000549ad85400000060090000005000000c9062b1161920000389a1a0584f00e99a360000000cac824b53410496a3800000600090483967a271900000a4d0a438e9816b41af0079a7ee56678ebaa06aa8b1c06a5c2380734ac5000000c1cc1a1912024998f0340b09e034d757c56772a25680000324822d6835e02079a7e600000181934f0112341925a1b1e241d04eb8ce3410d35d5f012808afd00000175
private def o6q2x89 : List Note := unpackNotes 33 582 90 92 581 582 0x2c4b028372c0a0cca0c46e7164a0000549ad854000000302092d4d0910496a380000064831330c2b280000e268340b09e01a6babe5628c571d05eebb2908a26ea7000000c01e69fb819e3aea8489fd6c3c480e695826287edbe100000a4d1c77596fe01a6babe0518ae3a2e91cf3c571201e69fb8a8cf1d7640000031e194f54b12881cd2b042c340b09e1a1f5cdb5011c21aa480000324820d35d5f01880b214e80000072829115494d00000179
private def o6q2x90 : List Note := unpackNotes 30 583 90 27 581 582 0xb12c0a0b9605065280000004c488d73c80000a91ad81e9cbe0a81a6babc0a315c7048acecdf80000062403cd3f65a748df940000388d0526a4e013b5b6301f5cdb44e53e9c700eb78d0c00000301a6babc0a315c700e79e2b0900f34fd92a1fb6f8000005234106864fb0313b5b6301f5cdb416138b2ee12069aeaf091462b90000000c083935a4848203cd3f602149a93802052744c031295bbb000000ce9
private def o6q2x91 : List Note := unpackNotes 30 583 93 28 583 582 0xdef1c893f360f4e7d6a885b0b5cc4b028329401e69fb03a46fae00000548d5415469f62a034d75780a315c70073cf148000000c4803cd3f6087edb9800000711a034327d809dadb1807d736d108a7d38e06c6774f5a000000300d35d5e028c571c00e4d6921200f34fd8689361d61200000149104276b6c6020fae6da01013934a8482069aeaf010a315c80000000c0813280a424100f34fd8081a193ec04052744c0214addd8000000ce9
private def o6q2x92 : List Note := unpackNotes 25 583 64 28 580 582 0x6506def02b13d9d7cd4b0b616b984d84a46250518ae3801888ff6891506b60aa34fb002a07d736d00029f4e3800123a5565d01120a315c7002916d6c211c0d01a193ec000149d130002540984004726b4235202240fae6da004229f4e38002e330237d00120a315c700150fea0440a1104052744c000642435514006820fae6da000320d614460234190ddc69200120c807c13a066d
private def o6q2x93 : List Note := unpackNotes 22 583 64 28 580 582 0x6506def02b13d9d7cd4b090745f84d84a462503eb9b6801688ff6891506ae072bc6c002a0149d1300025409840006b4235202240fae6da00422dad842381a484215e6800180aa441c000c12e680017144327a808900a4e89800a895026100078b937b2400481f5cdb400374aca5b40510820293a26000206b0a23011a0c85102290675
private def o6q2x94 : List Note := unpackNotes 19 584 64 27 581 581 0xd7c1c49f589ecebe3588cb0dd084d84a461283eb9b68002dad826540d881420ca800a80a4e898002540984000b937b1c04241f5cdb40089d25e2f1c06840dafd8c00102a91070004609734000b213321301090149d1300124a8130800195f89d4800483eb9b680018a77cd221ea5
private def o6q2x95 : List Note := unpackNotes 19 584 64 27 579 70 0x32f83893eb13d9d7c6a5862377684d84a46128a052744c00b4b6b6099503570fd364c0015140aa441c0028c12e68000521332130109140a4e8980089d25e2f1c0685dafaf0000b297450004ba4688001bf66e501090154883800304b9a0000f6b37a800480a4e89800277cd221ea5
private def o6q2x96 : List Note := unpackNotes 19 584 64 27 579 69 0xd79bf97f589ecebe3588751d0684d84a4612940a4e8980053a4bc42540d8819a918000a940aa441c0051825cd000147b59bcc0424a052744c002a3a9d801c068201d3e8000b297450004ba4688001999bc501090154883800304b9a0000a4a6fc800480a4e898001ade9061ea5
private def o6q2x97 : List Note := unpackNotes 17 584 64 27 580 69 0x35bdf820d627b3af8d6231ca612136129184a50293a2600151d4eb915036213a58e2002a502a9107001460973400051494df7010928149d13000b31465bf8e0441652e8a0009748d10001eb0592021202a9107002432ba3e000680a4e898000dd6a641ea5
private def o6q2x98 : List Note := unpackNotes 15 584 64 27 580 70 0xcb7bf041ac4f675f1a962750fb6136129184a2815488380254753ae4540d4c0fa93e8005450b29745000a25d234400143d60b240424502a9107001b31eb4490e05520e43b6004341652e8a00032ba3e000680aa441c000dd6a641ea5
private def o6q2x99 : List Note := unpackNotes 12 584 64 27 580 69 0x196f7e083589ecebe35589d43ed84d84a4612944ba468801d31c183a540d781f527d000ad429a2d900018841fe002caa1573c0425a25d2344004b5abd523621484d22c9001148b2d95c1ea9
private def o6q2x100 : List Note := unpackNotes 11 584 64 27 580 69 0x32defc106b13d9d7c6ab0b2819d09b0948c25285345b2002a6383074a81a51397c2a0015019dd39000200778000391027c88084a429a2d9000972b418c6c6202ad31e1ea9
private def o6q2x101 : List Note := unpackNotes 10 584 64 27 580 69 0xd6cb7add589ecebe35886f73a184d84a46129429a2d900093c5d778540d047de76000a80cee9c8001003bc0000c7cfa7ac0424a14d16c8004b940e3e54d9
private def o6q2x102 : List Note := unpackNotes 10 584 64 27 579 69 0x1ac9c428ab13d9d7c6b115c40db09b0948c25285345b2000a8e9c888a81a01f4fdf0015019dd390002007780000bb48298084829a2d9000316b4a654d9
private def o6q2x103 : List Note := unpackNotes 10 584 64 27 579 69 0x32c9c428ab13d9d7c6ab0e96fe909b0948c252819dd3900228e9c888a81a0bc8488001501aa48180011ad59c00081dfb0808480cee9c800316b4a654d9
private def o6q2x104 : List Note := unpackNotes 10 584 64 27 579 69 0x1ac38dc22b13d9d7c6b111b231d09b0948c252819dd39000aaaec2bca81a025f891001501aa48180011ad59c000690616808480cee9c8002e5017254d9
private def o6q2x105 : List Note := unpackNotes 9 584 64 27 580 69 0x6ab5d215ac4f675f1ac472fb40c26c2523094a06774e4002cd3168cc542101aa48180011ad59c00010a123808480cee9c800234378c54d9
private def o6q2x106 : List Note := unpackNotes 9 584 64 27 579 69 0x1556ba42b589ecebe3558b174c684d84a4612940d5240c0116e74a7c54210c1139e800048ceb000023e097008480d5240c00234378c54d9
private def o6q2x107 : List Note := unpackNotes 9 584 64 27 579 69 0x1556ba42b589ecebe3558b174c684d84a4612940919d6000d68d9a2054210943b7080015304100004b84ee808480919d60001da873054d9
private def o6q2x108 : List Note := unpackNotes 8 584 64 27 580 69 0x2aad74856b13d9d7c6ab0160b5309b0948c2528943b7080233ac805e15094146b8620005aea2e008484a1db84001da873054d9
private def o6q2x109 : List Note := unpackNotes 8 584 64 27 579 69 0x455ae90ad627b3af8d5602c16a6136129184a50a35c310035ac805e1509407d66da00019f78b8084828d70c4001556c8054d9
private def o6q2x110 : List Note := unpackNotes 6 584 64 27 580 69 0x74c03c7cd627b3af8d4e5017b16136129184a50a35c310015ac805e1509407d66da00687e213652e5
private def o6q2x111 : List Note := unpackNotes 5 584 64 27 580 580 0x34c03c7cd627b3af8d5ca02f62c26c252309407d66da004e8802b854291004c3c452e5
private def o6q2x112 : List Note := unpackNotes 4 585 64 27 580 3 0x4300f1f3589ecebe1a8280bd8b09b0948c129029febf0029cf0239c034d0d
private def o6q2x113 : List Note := unpackNotes 4 585 64 27 579 67 0x298078f9ac4f675f0d45017b1613612918250415ee4000b96aa8c034d0d
private def o6q2x114 : List Note := unpackNotes 4 585 64 27 579 68 0x498078f9ac4f675f0d44808a92136129182502122c3000b96aa8c034d0d
private def o6q2x115 : List Note := unpackNotes 4 585 64 27 579 68 0x498078f9ac4f675f0d43cf013a136129182500b3f92800b96aa8c034d0d
private def o6q2x116 : List Note := unpackNotes 4 585 64 27 579 67 0x298078f9ac4f675f0d43cf013a1361291825082a38b00095f1e14034d0d
private def o6q2x117 : List Note := unpackNotes 4 585 64 27 579 68 0x498078f9ac4f675f0d42b8577e136129182503cf91c00095f1e14034d0d
private def o6q2x118 : List Note := unpackNotes 4 585 64 27 579 68 0x498078f9ac4f675f0d40f977521361291825032beee80095f1e14034d0d
private def o6q2x119 : List Note := unpackNotes 4 585 64 27 579 68 0x68e6dc37ac4f675f0d435fea5a1361291825032beee80095f1e14034d0d
private def o6q2x120 : List Note := unpackNotes 4 585 64 26 579 67 0x29cdb86f589ecebe1a8d7fa9684d84a460943c664a8006b0f004034d0d
private def o6q2x121 : List Note := unpackNotes 4 585 64 26 579 68 0x49cdb86f589ecebe1a87fa33504d84a460946f689b4006b0f004034d0d
private def o6q2x122 : List Note := unpackNotes 4 585 64 26 579 68 0x685b52d1589ecebe1a8398f9984d84a460946f689b4006b0f004034d0d
private def o6q2x123 : List Note := unpackNotes 4 585 64 26 579 67 0x285b52d1589ecebe1a8398f9984d84a460944bcdb7c0059418e8034d0d
private def o6q2x124 : List Note := unpackNotes 4 585 64 25 579 67 0x28b6a5a2b13d9d7c350e63e6613612918252d66a780005f40b0034d0d
private def o6q2x125 : List Note := unpackNotes 4 585 64 90 579 68 0x34589ecebe1a8ce720584d84a46094b59a9e4000be8162034d0d
private def o6q2x126 : List Note := unpackNotes 3 585 64 25 580 68 0x3659ce40ac39dc594592d66a780005f40b0034d0d
private def o6q2x127 : List Note := unpackNotes 3 585 64 25 579 68 0x491d8a1ec39dc59459257108c0005f40b0034d0d
private def o6q2x128 : List Note := unpackNotes 3 585 64 24 579 68 0x9062605b0e77165164a90f420005f40b0034d0d
private def o6q2x129 : List Note := unpackNotes 3 585 64 23 579 68 0x12b0aa7cc39dc594592236fc0005f40b0034d0d
private def o6q2x130 : List Note := unpackNotes 2 8 64 24 580 68 0x266730cd9873b8b28b82fa05801a686
private def o6q2x131 : List Note := unpackNotes 1 8 28 24 3 579 0x4cc638ec33b1f0b4
def plan6q2 : List Round := [(10,o6q2x0),(61,o6q2x1),(119,o6q2x2),(348,o6q2x3),(543,o6q2x4),(1166,o6q2x5),(2947,o6q2x6),(3848,o6q2x7),(7809,o6q2x8),(11774,o6q2x9),(14245,o6q2x10),(20332,o6q2x11),(32877,o6q2x12),(50489,o6q2x13),(57691,o6q2x14),(83963,o6q2x15),(105882,o6q2x16),(118326,o6q2x17),(162292,o6q2x18),(197743,o6q2x19),(261426,o6q2x20),(368872,o6q2x21),(433585,o6q2x22),(468962,o6q2x23),(546165,o6q2x24),(588159,o6q2x25),(679364,o6q2x26),(1083936,o6q2x27),(1227083,o6q2x28),(1467814,o6q2x29),(1555421,o6q2x30),(2053685,o6q2x31),(2166190,o6q2x32),(2531555,o6q2x33),(2941299,o6q2x34),(3240818,o6q2x35),(3732271,o6q2x36),(4277607,o6q2x37),(4472013,o6q2x38),(5545264,o6q2x39),(5781200,o6q2x40),(6275577,o6q2x41),(6534330,o6q2x42),(8258831,o6q2x43),(10304056,o6q2x44),(11063491,o6q2x45),(11458577,o6q2x46),(12280398,o6q2x47),(13595036,o6q2x48),(14055844,o6q2x49),(16538025,o6q2x50),(18176960,o6q2x51),(19934794,o6q2x52),(21817143,o6q2x53),(22473252,o6q2x54),(24530581,o6q2x55),(25978498,o6q2x56),(26726033,o6q2x57),(30708545,o6q2x58),(37011975,o6q2x59),(38978966,o6q2x60),(39991354,o6q2x61),(42075163,o6q2x62),(50015053,o6q2x63),(53741324,o6q2x64),(60409697,o6q2x65),(61814515,o6q2x66),(64697512,o6q2x67),(69209634,o6q2x68),(75588028,o6q2x69),(80653661,o6q2x70),(85969737,o6q2x71),(89656928,o6q2x72),(95408521,o6q2x73),(103502487,o6q2x74),(107737340,o6q2x75),(116595554,o6q2x76),(128423603,o6q2x77),(130893217,o6q2x78),(143779788,o6q2x79),(146467188,o6q2x80),(154755766,o6q2x81),(160473625,o6q2x82),(169345680,o6q2x83),(181741270,o6q2x84),(188188231,o6q2x85),(191475284,o6q2x86),(198178383,o6q2x87),(219346552,o6q2x88),(234371394,o6q2x89),(242166869,o6q2x90),(258339575,o6q2x91),(266723142,o6q2x92),(279679019,o6q2x93),(307000902,o6q2x94),(311742141,o6q2x95),(356925699,o6q2x96),(373025107,o6q2x97),(401060175,o6q2x98),(418622279,o6q2x99),(436754938,o6q2x100),(442928057,o6q2x101),(461840496,o6q2x102),(494699149,o6q2x103),(515237580,o6q2x104),(536408990,o6q2x105),(543609010,o6q2x106),(565644440,o6q2x107),(588343089,o6q2x108),(603850478,o6q2x109),(611718133,o6q2x110),(660550758,o6q2x111),(703429984,o6q2x112),(712250315,o6q2x113),(730139562,o6q2x114),(757602647,o6q2x115),(785833279,o6q2x116),(795416501,o6q2x117),(854769496,o6q2x118),(875272801,o6q2x119),(906716613,o6q2x120),(949950439,o6q2x121),(1006145595,o6q2x122),(1052867449,o6q2x123),(1113536148,o6q2x124),(1163928766,o6q2x125),(1202831123,o6q2x126),(1242700611,o6q2x127),(1269825410,o6q2x128),(1325404700,o6q2x129),(1368271485,o6q2x130),(1397421386,o6q2x131)]
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
private def o71q2x0 : List Note := unpackNotes 2 71 0 2 2 2 0x92e94
private def o71q2x1 : List Note := unpackNotes 15 582 69 68 68 68 0x95d5d01c1c865000000000001e9752a81
private def o71q2x2 : List Note := unpackNotes 28 582 70 70 582 70 0xd05b9651410c141028205040a0817b02fa286141028205045e081411aee1b2000143000000001830500108ba8281
private def o71q2x3 : List Note := unpackNotes 41 582 71 71 583 582 0xb40e3dac8080117810de0c710a0c0200400801002004008e759352002f0000005060000002a226408060601418100401004010040100401005942ea08281
private def o71q2x4 : List Note := unpackNotes 44 583 72 72 584 582 0xb4067ea468040045e0200200200214606294140c010010010011ccfabb8800bc06000503000000000e4290017800030002818000000a84ac8c890c06024140c4820092d282d1
private def o71q2x5 : List Note := unpackNotes 44 583 73 73 584 582 0x2901afd9588040040045e0200200200200200215e1620180239ab49ab40002f00000180140600000e4473880005e001406000000c0000a8c9245264018090280c48043f90cf5
private def o71q2x6 : List Note := unpackNotes 44 584 74 75 584 582 0x1480b83e34855e16200c0117808008008008008008008008008e6aca9ad2000178000000000030390832b40002f0000000500c0000108018e22c94028064a00301204922b5843d9d
private def o71q2x7 : List Note := unpackNotes 44 584 75 76 584 579 0x1497942420100100300200215e16200a00c010010010010010010ab37b7220000a00c00000000000018004fcb480000000000000014018001f8ad09401401928006024090acca8a9d1
private def o71q2x8 : List Note := unpackNotes 44 585 76 77 584 582 0x1480a56e59422010010011780857858800c010010010010010011cd5922d2940000602f00000500300000001c86ce7220000500302f000c0000000000640f71690003012024b044d64a229b25
private def o71q2x9 : List Note := unpackNotes 44 585 76 77 584 582 0x290170ff128d4020020022f010010010010010af0b100180200239ab4a7cb480005e00000600000003911ed2940002f00000500300001800000a8a8c6ce342a000c048090097e2256b49
private def o71q2x10 : List Note := unpackNotes 44 585 77 78 584 582 0x16d7a23712114ac40050018022f010010010010010010010010010011cd59c26e29001780000000000c0005001800e449fa5a4005e0000002800c0000000060112110bc942210003012024019b294c8371
private def o71q2x11 : List Note := unpackNotes 44 585 77 79 584 579 0x130d7871148040042bc2c4002800c010010010010010010010010ab221f1250001400600000000000030000037fdc5200000000000000140060001801088f34b2884000602404803301d55c3a5
private def o71q2x12 : List Note := unpackNotes 44 585 78 79 584 579 0xa77f9e1452010010af0b1000a001802002002002002002002002156617d8750000000280060000000018000021f68928000a001800000000000000300211b6e71488400060240028006090066f4aa88bd9
private def o71q2x13 : List Note := unpackNotes 44 586 78 80 584 582 0xb404f29fcb1074020022faf0003162000a00180200200200200200200200239ab27739e24005e00002800600000000000019c8611d8750000602f00001400300000000003210b74494000280062c9409400030d198d2189a60d
private def o71q2x14 : List Note := unpackNotes 44 586 79 80 584 582 0x5a028a9f156411008008bc040040042bc000c588002800300400400400400473567936f2d400000cbc0000500060000000000e44ebe9e24005e000018000000000190c019875000061612012000280031a6b82aace265d
private def o71q2x15 : List Note := unpackNotes 44 586 79 81 584 582 0x29013271e4e90d4020020022f010010010010010af0b10003004004735645438aba0001780000018000140018000001c87916f2d40002f000140018000000030000015151389a785054000180900900961ba32fe681
private def o71q2x16 : List Note := unpackNotes 44 586 79 81 584 582 0x2daf3f9fff450a56200050006008bc04004004004004004004004004004735664d7c9da002f000000000003000028003001c88a671574005e0000000028003000000006011211e1fbcb108400018090090066cb23cdf6a9
private def o71q2x17 : List Note := unpackNotes 44 586 80 81 584 579 0x51c671c72148040042bc2c4000a0006008008008008008008008008559fccdfd2400014000c0000000000001800003261b27680000000000000014000c0000c008489ce8ab2108000301201200cedc66c0b6dd
private def o71q2x18 : List Note := unpackNotes 44 586 80 82 584 579 0x26185e188852010010af0b100014000c010010010010010010010010ab2389e38f4000000014000c0000000006000007f1f7f49000028001800000000000000060042323db27684200006024000500030240198d347d61711
private def o71q2x19 : List Note := unpackNotes 44 586 81 82 584 579 0x276d3bb6b429008008578588000a00030040040040040040040040042acc2ff618a8000000028000c0000000006000008e13471e8000000028000c00000000000180108fda67f450840000c0480480335ecad69b745
private def o71q2x20 : List Note := unpackNotes 44 586 81 82 584 582 0x29014e8be74720c8040042bc5f62000180200200200200200200200239ab3b66ddb6200017800050001800000000039185d6c315000000c05e000140006000000000074248dcf471e81202c940005000184a000061a2bbc44f66c775
private def o71q2x21 : List Note := unpackNotes 44 586 82 83 584 582 0x5a026ed4dbb5d034020022f010010010010af000062c4000280006008008008008e6ac9d11a747a002f0000300000a00018000000000390ed873b6c4005e0000050000c00003000000000321230a8cc3150240000616120001400030240698ca5a999fa7c5
private def o71q2x22 : List Note := unpackNotes 44 586 82 83 584 582 0x29014123704908620100100117808008008008008008578588000300473566ed1dbb610000bc000000018000050000c00001c89d09a747a0001780002800060000000001800015191da7676d683200003012012010debbdcabe7e9
private def o71q2x23 : List Note := unpackNotes 44 587 83 83 584 579 0x519d1a33a9062af0b10000a0000c01001001001001001001001001000060042ad0485a0925000000000000300000000140001801bb37376c200000000000005000060000180000324e71c9d1c819000018090048043cc6e60c52c1d
private def o71q2x24 : List Note := unpackNotes 44 587 83 84 584 582 0xa404a41ad483a82157858800018022f010010010010010010010010011cd5919cba33ad00000050000605e000000000000060391047da09250000bc00000000000014000181086ebccddb08b25000050000609400003012009245621fd6a96ec45
private def o71q2x25 : List Note := unpackNotes 44 587 83 84 584 579 0x12c2e3585da08402002000060040042bc2c4000140001802002002002002002156520c6a41e400000140001800000000000000300119c1a33ad0000005000060000000000000208b74124a128094000030120000a0000c0485663e17871cc79
private def o71q2x26 : List Note := unpackNotes 44 587 84 84 584 582 0x5a02661066611a054020022f010010af000031620000a00006008008008008008008e6acb0b5cb0bc40000180bc0000000140000c0000000722904f290790000005000035e00003000000000000c88ccfc8ceb40900005000030125809404a68ad5b76c8baccad
private def o71q2x27 : List Note := unpackNotes 44 587 84 84 584 582 0xa40545b1d45b4401001001178080080080085785880000c010010011cd59983b9984880005e0000018000028000180000000e45858e585e200017800000050000300000600000021112900329075022580000c0480240494ecd0ada580cf5
private def o71q2x28 : List Note := unpackNotes 44 587 84 85 584 579 0x25c2d35c2dd004004004004004004004004004000060040042bc0516b7516d10000000000300000000050000300000660ce66122000000000005000030000030000000111613f961788110000060240000a000060240298663eeedbad29
private def o71q2x29 : List Note := unpackNotes 44 587 85 85 584 582 0x5a026e42b3721882d008008bc040040040040040040040040042bc00006722e161970b74005e00000000000c00000e4516a728b68800bc00000000000140000600000600088e8cc06c6611a07400001809004803b4edc584f30d51
private def o71q2x30 : List Note := unpackNotes 44 587 85 85 584 582 0xb404e9aee74d81042010af0000197d880001400006008008008008008008008008008e6acdc83e6e43500178000000000000006039170accb85ba002f0000000000003a28b31945b445928000140000609400001809004922b90ab99e776d7d
private def o71q2x31 : List Note := unpackNotes 45 587 85 85 584 582 0xb405348ae9a46102a01001178080085780000c5880001400006008008008008008008e6ace9ad674d8500000301780000a0000300000000000391b902cdc86a002f00000c00000000000322e137970b7409004960886e59684034b19cb2cf80c9a2bd9849c72dcdb1
private def o71q2x32 : List Note := unpackNotes 45 587 85 86 584 579 0x94571ea2b9902a0100100100100100000c0080085985a80000a000030040040042bc9a44b4d232800000c000000000050000180000000074d5b3a6c28000000030000000000001b8f1cdc86a04802400d65968403432cb2cf80c86620105f544ade5
private def o71q2x33 : List Note := unpackNotes 45 587 86 86 584 579 0x97c5665f15e815008008008008008000060040042cc2d40000500000c010010010af28ae0ca2b9d000001800000000000001400003000009a43b26919400000001800000002800006000000001d345c74d8502401200000a0000181acb2d08068659659f0190ccdff1b2c664e19
private def o71q2x34 : List Note := unpackNotes 46 587 86 86 584 582 0x16809b9e5e6e79c809008008bc040040040040042cc0000316a00002800006008008008e6bcbe2a72f8b04005e0000006000000000028000060001c8a2b7328ae74005e00000000180000000280000600010869347e64d23280d3c000018090048000028000063544afa83849e60a6012492a8374b66d24e59
private def o71q2x35 : List Note := unpackNotes 46 587 86 86 584 582 0xa404f372f3cdcd4168040040045e0200200200200200200216e17200000dcd99b9e466e79e80005e0000000000c00000500000c0003917c52e5f16080005e00000000000a00001800000c00291e74ea515ce931965967c06400000c0480000a000018090144afa849094fc53b3f54e85
private def o71q2x36 : List Note := unpackNotes 46 587 87 86 584 582 0x5a028c2ef9185e9042010b700000cbee400005000006008008008008008008008008008e6ccf37231e6e72002f000000000000000600000280000372373c4c6e79e800bc000000000000a00000c0002117c4a62f8b04512bea2612798298048659659b00000606400000c048024d1de9b9b605520eb5
private def o71q2x37 : List Note := unpackNotes 46 587 87 86 584 582 0x290150554ca0aae811008008008bc042dc2e400000c010010010010010011cd9a30ba64617b40000003000001400001af00000000000e479b878f37390000bc00001800000000000001400001a11b9d96373cf400000602401298144afa8093cc14c025131a4edb66467cefd
private def o71q2x38 : List Note := unpackNotes 47 587 87 86 584 579 0x2a7f7d94ff050220100100100100100100000c0080085b85c80000a00000c010010b350551ca0ab08000000600000000050000060000000046170c8c2f6800000005000006000003000000000003cdb1c79b9c800000c0480240512bea024f30530090adc940a00000c0a91d0884d6d2e1af1d
private def o71q2x39 : List Note := unpackNotes 47 587 87 87 584 582 0x2d013411e66823f401001178080080080080080085d80000317a0000140000180200239b729fdde53fc24005e000000018000000000050000060039141537282ac2002f000000000a00000c0000030000001486b62a25230bda035747af9b00000600000180900480512bea024798298049252ecf3f74c9b4f59
private def o71q2x40 : List Note := unpackNotes 47 587 87 87 584 582 0x52026c921cd9246829008008008bc040040040040040040040042ec723411ce6823f40002f0000000000018000005000006003914fedf29fe12000178000000000000a00000c000003016848550b1282ac20257155c940a00000c0a91ebe7c00000180900480512bea1242d6ad47d8ca8f85
private def o71q2x41 : List Note := unpackNotes 48 587 88 87 584 582 0x520275daec75db140c8040042ec5f7a000003004004004004004004004004736e6c91ec6c92440002f00000000000e468234c6823f4000000180bc00000000000050000030018a6d9008a7f848b62b09b002895f517091e60a6012155c940a0000060548f5f3e000000c44873d156c79756fb9
private def o71q2x42 : List Note := unpackNotes 50 587 88 87 584 582 0xb404f56dd8f56e280d008008bc040040040042fc000018c100000a000006008008008008e6ecebb578ebb64800bc00000c0000028000018000000000391b24671b2491001780000000600000000094b69c546823f447af9f000000636c5613a18ac26c00a257d45516cbc43d538d0c4549441404c42cd64d216d6ff9
private def o71q2x43 : List Note := unpackNotes 50 588 88 87 584 582 0x29014d8ce64d8cf2062010010011780800800800800800863864800000c011ce19eadaf1eadc90000bc000000001800000500000300000723aed3e3aed92000178000028000018000000000060000e5424a146c9245188a4070300891ebe7c000001862b09d0c5613600512bea116cbc42a71a18496e4a94dbe36a9821
private def o71q2x44 : List Note := unpackNotes 50 588 88 88 584 582 0xa404c1829cc182c40858e1920000030045e0200200200200200200200200239c326c66726c67d0000bc0000000000000060721ead9f1eadc90000bc0000000000a00000600000b43aecb63aed920a257d4116cbc41538d0c8ca4a21200000608920381804447af9f0000003062b09d062b09b152d934b0dd95b39855
private def o71q2x45 : List Note := unpackNotes 50 588 88 88 584 582 0xb404cfc5bccfc5e4054020022f010010c700000319200000a000006008008008008008008e70cc1826cc182d40000018000002800001af0000000000007226c65326c67d0017800000c00000000000000280000181687ab56c7ab72431584e831584d9180512bea08b65e20a9c6860a4a20a044901bfc00000c04447af9f112da9c5bdf6d1fd889
private def o71q2x46 : List Note := unpackNotes 51 588 89 88 584 580 0x9ae6258d731540540200200200200200000600400431c3240000140000060080080086199f8b18cfc5f4000001800000000002800000c0000000060c1163060b500000005000001800000300000000000013630789b19f431584e831584d800a257d4116cbc41538d0c1494414d094571f5004b84b4bc79800000c02447af9f05b81c89b157fc18bd
private def o71q2x47 : List Note := unpackNotes 51 588 89 88 584 579 0x273501e39a819015008008008008008000018010010cb0cd00000500000180200200218e6b987e35cc5900000060000000000000014000006000019f8a98cfc5f4000000006000000002800000c0000000060c08e3060b50c5613a0c5612e000003002895f5045b2f1054e34305251050128ae3ea00904b4bc7b802447af9f063a78bdb3c46398f1
private def o71q2x48 : List Note := unpackNotes 51 588 89 88 584 579 0x27fa84e3fd431015008008008008008000018010010cb0cd00000500000180200200218e73500639a81d0000006000000000000001400000600001ae6178d7316400000000600000000000050000018000067e21e33f17d0c5613a0c56136002895f5045b2f1054e33f00000185251050128ae3ea00904b4bc7b802447af9f063c672db6ca6e9925
private def o71q2x49 : List Note := unpackNotes 52 588 89 87 584 582 0x2d0183fc0641fe0d009008008bc0400400400400432c000018cd00000a000003004004004738eff506c7fa86a002f0000001800000000005000001800072734fe639a81d00178000000003000000002800000c000350923c77235cc5900923d7cf93800001862b09d0c5613600512bea116cbc42a719f800000c525105117cfa5d0b3788670d31803ad3a09861959
private def o71q2x50 : List Note := unpackNotes 52 588 89 88 584 582 0x2d014da56726d2b68188040045e0200200200200200200200219e000006344000014000006e72d07f7dc83fc22002f000000000018000000140000060001c8ff502c7fa86a002f0000000000000180006a320ef91cd40e87cfa5d03788672b096978f700488f5f3e00000060c5613a0c56136000000a0000030512bea08b65e20a9c686226bdf72fbd664b598d
private def o71q2x51 : List Note := unpackNotes 52 588 90 89 584 582 0x52025557471555d440859e1a2000000c0117808008008008008008008008008e72c9b4ab626d2b880005e00000000000000300000028000006e441fde7107f8440002f000000000000a00000180006a1fe9e387fa86a0512bea045b2f102a71a1958a4a20a07cfa5d01bc43380934bc7b802423d7cd80000060000006062b09d031584d8a9ac933956100ccd9c1
private def o71q2x52 : List Note := unpackNotes 52 588 90 88 584 582 0x29015d980f1766064044020020022f010cf0d10000006008008008008008008e72d555cec55575500000000605e00000000001c936951c4da5710000bc00000600000000000000140000036a41fd9f107f844000001831584e831584d9580512bea08b65e20a9c6860a4a20a0f9f4c20000018378867012d2f1ee00954d7eb8a664fe0fd9f5
private def o71q2x53 : List Note := unpackNotes 54 588 90 88 584 582 0x5a02ccdcfe3337448020022f010010010010010010cf0000031a200000a00000180200239cb5d98031766074005e00000000c000001400000300000001c9555cac55575500000005000000d780000000000c0000007263839913695c44a528a340dfc37065647af9f0000003062b09d062b09b00144afa822d97882a71a1829288283e7d30800000634459fc41441fe1101104945982c64fe0f9a19
private def o71q2x54 : List Note := unpackNotes 55 588 90 89 584 582 0xa404d3062e34c18e8148040040045e020020020020020020020021ae39199b9cc666e890000bc00000000000180000014000003001c8bb2fe62ecc0e80005e00000000a00000180000000000180e418f2011555d541538d0c0a4a21200000183e7d2e9786f10ce094a28d07f0dc1811ebe7c0000006062b09d031584d800512bea2a431c64b113695c408414cb72808c8513b8691df05a39
private def o71q2x55 : List Note := unpackNotes 55 588 90 88 584 582 0x5a02e657ae3995f080e8040045fb600000637400001400000300400400400400400400400473aed3061634c190800bc000000000000000033933372d8ccdd12000000c05e00000000000000a000001800e4bb2f5e2ecc0e80144afa97916cbc41538d0c14944141f3e98400000306f10ce129451a1fc370608f5f3e00000060c5613a225bb530522aaba88168532dca044e75546df8475a61
private def o71q2x56 : List Note := unpackNotes 59 588 90 89 584 580 0x4f3f03e3cfc1480e80400400400000600400436c37400000a0000018020020020020021ae732bcf1ccaf9400000000028000006000000000000000c0d305e634c190800000180000000000000033370d8ccdd12002895f5022d97881538d0c0a4a20a07cfa5d01bc43382528a341fc3706047af9b000000c000000c0c5613a6aa5e1da2ecc0e8413e1f70464127cc600000180c8848462054012e3a80a180a65b9408979d8a734dbc5a95
private def o71q2x57 : List Note := unpackNotes 60 588 90 88 584 582 0x5202faf5363ebd528068040040045e020021d61da000000c010010010010011cf3bcfc098f3f05a0000000032f0000000005000000c000000e4e657763995f280005e000005000000c0000018000000003910e9878d3064211ebe7c000000c18ac274bcc56136002895f5045b2f1054e343052510507cfa5d0378867094a28d212db3d68ccdd121d4050c0a65b944c255c0aa401209f0fb8a8a972502800000602a78de219c448511d9a79273ddac9
private def o71q2x58 : List Note := unpackNotes 60 588 90 89 584 582 0xb405205a8e4816a681a8040045e020020020020020020021de0000031e2000005000000c011cf59f5ea3c7d7aa900178000000000c000000a0000018000001c8f3f0063cfc16800bc00000000005000000c000000c00000e475858d1ccaf940de219c129451a5e7f0dc1811ebe6c0000030000003031584e818ac26c002895f5022d97881538d0c0a4a20a4aac33f48d3064206f10ce2e121188150048750143014cb728092b8154802409f0fb8698993db37f8e261b09
private def o71q2x59 : List Note := unpackNotes 61 588 91 89 584 579 0x77ab7161c56e2c681abc400000a000000c010010010010010010010010010000018010010eb48169b8902d5100000000000018000000000014000001801f5e9fc3ebd5480000000000000a000000c000000c000000dd728a1e7e0b40de219c129451a0fe1b83023d7cf8000000c0c5613a062b0970000006002895f5022d97881538d0c0a4a20a14ebf250e657ca06f10ce02423102a0090ea027e000000c0a65b940495c0aa401204f87dc11f93c212d0cb7acc626581b39
private def o71q2x60 : List Note := unpackNotes 64 588 91 89 584 581 0x3cd6e03662dc06e40d5ea000005000000600800800800800800800800800800000c00800877ab715dc56e2c880000028000003000000000003000000001205a4e240b54400000000000000180000000050000006006b36c90faf55206f10ce094a28d07f0dc1811ebe7c0000006062b09d031584b800000300144afa8116cbc40a9c68605251050a3f96e879f82d03788673a5aeb269729138dc0ea028602996e52286829c8b2d80a2c000001809f0fb823f27840696e696401a12500d56ccd59161b61
private def o71q2x61 : List Note := unpackNotes 66 588 91 89 585 580 0x1febbc283177851206a8080000140000018010008004002001000800400200100000180080041f6b701a316e037a000000a000000c00000000000c0000000056e2b38adc591000000500000060000000000000180000016210844816a881bc43382528a341fc3706047af9f0000001818ac2740c5613600144afa8116cbc40a9c67e000000c1494414288e0c21f5eaa40de219c16bac9a0a44e3703a80a180a65b9421a0a720b6028b0000006027c3ee08fc9e1247cfa5d0401494f0c2016b303121ba9cd4f8989b95
private def o71q2x62 : List Note := unpackNotes 68 588 91 89 585 579 0x10762c58b8c58b1d03542400000a000000c0080040020010008004002001000800000c0040021035de1398bbc28d00000050000006000000000006000000002dc064c5b80de8000002800000300000000000000c00000075d7c22b716440de218c00000184a514683f86e0c08f5f3e0000003031584e818ac26c002895f5022d97881538d0c0a4a20a131bdb91205aa206f10ce0b5d64d052271b81d4050c0532dca10d053905b0147804f87dc11f93c207cfa5d000a4a5800000302016b3042ae6c87d7aa910de219c2311ed8a0d4f8985bc1
private def o71q2x63 : List Note := unpackNotes 71 588 91 90 585 582 0xb61e75691d8ead24102944400000500000060045e01000800400200100080040020010008e61662c5858c58b210000002800000302f0000000000000180003917784c62ef0a34000000a000000c0bc000000000000000180e4245c338b701bd02a719f800000302928829787cfa5d00de219c094a28d03f86e0c047af9f0000000c062b09d018ac26c00144afa9ca35c06515b8b22001494b000000602016b32f17a346e01bc433816bac9a052271b80ea0286014cb72821a0a7205b01478027c3ee047e4f08c931bdb91205aa21c1a31bc9780340de219c0344320b1006820a65b94043a1f28a4dcd0429bd9
private def o71q2x64 : List Note := unpackNotes 75 588 91 90 585 581 0x13f143ac7e287881480200108d847400000500000060040020010008004002001000845cead22f1d5a48a00000050000006000000000000000600000c58af718b1642000000500000060000000000000000018004d7937177851a054e33f0000006052510501f3e974037886702528a340fe1b83011ebe7c0000003018ac274062b09b000512bea116421c8b701bd000a4a580000030100b59817a346e01bc433816bac9a052271b80ea0286014cb72821a0a7205b01478027c3ee047e4f082284af22b7164550a96e0a000000c1009d4123c5e8d1b806f10ce345aeb268100497521c3a80a180532dca052553a74e5d3179c0d
private def o71q2x65 : List Note := unpackNotes 78 588 91 89 585 582 0xb4031b9fc72373fa203a0080045f2b0000018968000014000001801000800400200100080040023993bf1437c7e287a800bc0000002800000300000000000000067275690b8ead2450000000605e000000000000e4c58ab318b1642000000a000000c0a257d4bc45b2f102a71a1814944140f9f4ba037886704a514683f86e0c08f5f3e0000003031584e9c9e98cfa2ef0a3404f87cc000001847e4f0978f9f4ba001494f0100b5982f468dc06f10ce0b5d64d052271b81d4050c0532dca10d053935611a2b45b80de8104f87cc000001810805acc8c7fa15b02a5b808013a82417a346e037886705aeb2680092ea40ea028602996e502d8c2796f0af705c35
private def o71q2x66 : List Note := unpackNotes 82 588 91 89 585 582 0x2900c88e10c911c268068020010008bc0200109b84e4000000c0080040020010008e6671b9fbb2373faa00000000197800000a000000c0000000001c9f8a1963f143d40002f000001400000180000018000000003928c88cc756922823d7cd80000030000003031584e978c5613600144afa8116cbc40a9c686052510503e7d2e80de219c129451a7201da758c58b21075013f00000060532dca10d05392f2d80a3c027c3ee08fc9e103e7d2e8005253c0402d660bd1a3701bc43382d75934e5067ad5177851a0ea027e000000c0a65b9423812925e1d129f804f87dc0402d6607fa15b02a5b808013a82417a346e037886705aeb2688885dc36922dc06e408410690c82c401a086f10ce022059bcf0af705c35
private def o71q2x67 : List Note := unpackNotes 84 588 91 89 585 582 0x148065f82ce4bf05b40c40100080045e01000800400209008012a38524000000c008e68722383724470a200017800000000018000001ca373f5646e7f540002f0000014000001800000000001800039242677c7e287a83e7d2e80de219c129451a5e7f0dbf8000003047af9f0000001818ac2740c5613600144afa8116cbc40a9c68672f342008ead2450bd1a33000000606f10ce0b5d64d2f29138dc0ea028602996e5086829c82d80a3c027c3ee08fc9e103e7d2e8005253ce4da4fe518b164217a3466000000c0de219c16bac9a5e0125d481d4050c0532dca11c094901d129f804f87dc0402d6607fa15b02a5b808c825e531c22ef0a240241bc43382d75934043a41cd3b00e963fd0ad868a96e020211382a3cfc1f8bdc65
private def o71q2x68 : List Note := unpackNotes 85 588 92 89 585 581 0xa7854400000a000000600400200100080040020048021b4b97e0ad897e0b880680000000000000c4800900000005000000300911c138911c2880000000000000a00000060000000300000afe8bf11b9fd50c087e501cd1a880805acc1fc36fe000000608f5f3e0000003031584e818ac26c002895f5022d97881538d0c3aa0aa21f8a1ea17a346e037886705aeb26829138cc000000c1d4050c0532dca10d053905b0147804f87dc11f93c20d0945102a71a182d423043ab49142f468cc000000c0de219c16bac9a0024ba903a80a180a65b94238129203a253f009f0fb80805acc0ff42b6054b7013ad2f540862c590ae5e8d19800000181bc43382d75934882430578a00908532dca042016b302064f068b049c05cec0121fe856c0a96e0203af9829987dbb45c99
private def o71q2x69 : List Note := unpackNotes 83 588 92 89 585 583 0x6c0200000030150040020480400900431a9d13c25c513c2b403400000014000000c056000004800903d4bf052c4bf05c40340002f000002400480000002800000180e52237e3122385102895f5022d97881538d0c5e29288285e54ed40fe50fe02016af00000030fe1b83023d7cf8000000c0c5613a062b09b1c9c76fb22373faa11f93c20d0945102a71a18bc2016af00000030bd1a3701bc43382d759341489c6e0750143014cb72843414e416c051e39784e8343f143d40805acc0ff42b6054b70117809d41a000000617a346e037886705aeb2680092ea40ea028602996e508e04a480e894fc82c8e4a48756922859e144f600000060ff42b6054b7011395707d20bd1a3701bc43382d759344246968486c750143014cb7280805acc0193c1a1106ac51f943162c74034087479015202502064f0680401724d87dbb45c99
private def o71q2x70 : List Note := unpackNotes 78 588 92 90 585 582 0x5804000000604a008c696b171758b17182806b6000000180a80048009062513c20c513c2b40340000000a0000006ac0000018000004800907a4bf040c4bf05c403418ac274062b09b2f002895f50116cbc4054e34301494414247d159a80240805acc0fe1b7f0000003023d7cf9c899fea91223851086829c816c051e5e04f87dc08fc9e103425144054e34300805abc000000c17a346e01bc433816bac9a052271b80ea0286725d20aa446e7f54238129201d129f97813e1f700805abc000000c0ff42b602a5b808009d41205e8d1b806f10ce05aeb268004975203a80a19ca1eb2e90fc50f50100b5980193c1a5e2022d140f0a27b000000303fd0ad80a96e02055c1f4817a346e01bc433816bac9a046968480ea02863a64725243ab491438b3299f00000030064f0680486d054a0092c3fd0ad86854b70101048f29622009041bc433808746937bd9434661cd9
private def o71q2x71 : List Note := unpackNotes 70 588 92 89 582 582 0x16000000181283158b8b6c58b8c14035b0000014000000c0540000000c24004831083c674513c2b4034100b5983f86dfc000000c11ebe7cac000003031584e818ac26c01237247280242a71a19e959e46a25f82e201a2d759341489c6e07501432f0a65b9421a0a720b6028f009f0fb84ac0bc620090a9c68602016af00000030bd1a3739198c404488e1442d75934004975207501432f0a65b9432fcd320b6028f009f0f980000018100b5981fe856c0a96e02004ea0905e8d1b9ca26c6ba2373faa16bac9a08d2d0903a80a1978532dd200000060402d6600c9e0d04045a283c289fc0ff42b6054b701055c1f482f468dcc5bd939d0fc50f50b5d64d010805acc0478083d1f2d25cac000000c2cca68c0193c1a32601098899133d1607fa15b02a5b8086a4280fa0e53fab584cada7e19a2e18a1d01
private def o71q2x72 : List Note := unpackNotes 63 588 92 25 581 582 0xb0000008000000c094000000989497cf22c5c60a01ad82e4a04000000602a08f5f3c0000002120000000024000000189c5e1ec289e15a01a0402d640bd1a320000006ac1bc43302d759301489c6c0750142014cb72090ae0550012027c3ecf4bb553c12fc17100d004ea0805e8d1b2f06f10cc0b5d64c00125d401d405080532dc82470f204004809f0fb00805ab800000181fe8569c8f2706824470a20ab83e805e8d1b2f06f10cc0b5d64c046968401d405080532dd0000000c0402d6400c9e0c04045a203c289f80ff42b4e4cfd16211b9fd5090a03e029fd5a97837886605aeb2800000030100b5901e020f01692e5c0b329a20064f06030084c01133d1407fa15a229274c107e287a8188661d7c000000c044104dd47405a248f5b0068203278300b441c2a800d042e01f8a2e18a1d01
private def o71q2x73 : List Note := unpackNotes 54 588 92 25 581 581 0x8819659e000000604a00000001a7ef942c5c60a01b52066274000000c0541d405080532dc805702a8009013e1f61a4c26a144f0ad00d1e31f8e05e8d19000000301bc43302d7593000497500750142014cb720387902002404f87d8d08a5e704bf05c40342ae0fa017a346c037886605aeb260234b4200ea028402996e424b9b8d20048832f8303c289e800000181fe85683321490488e14424280f80a7f56a01bc43302d7593023d754807501420832f81000000305994d10032783018042600899e8a03fd0ad08aa10908dcfea910cc3af8000001808813751d221e020f0101bfa9c58b329a20064f061230084c0100285a8187fa15a3a8fd25ab2a6991d35
private def o71q2x74 : List Note := unpackNotes 51 588 92 26 584 582 0xcebd28357ae4f1a4a06a58365bc90000003025014cb72311d1aaa42c5c60a01ad881989d000000301501bc433016bac98241cad6680240532dc8c4c302fe0a27856806878c7e3807fa1560000006ac152dc00121407c04cb5b28037886602d75930480c15e200480a65b91e89e6c6812fc17100d044cf4500ff42b4bc152dc00121407c029fd5a8037886602d759304854dcb000484197c180b3299e00000060064f062d204747824470a2000a16a00ff42b48c152dc014890a03e0101667ce0206f10cc8c4197c08000001804dd47403c041e001bfa9c05994d100193c184424fbbab211b9fd10150434248f5b0068204dd474041e020f00848364592009040327830082af638b2a6991d35
private def o71q2x75 : List Note := unpackNotes 44 588 92 26 581 582 0x32982031dc9e34940d4b00b9846000000604a0378866623a3554858b8c14035b059f8fa000000602a07fa15a0152dc004808cb2700480de2199898605fc144f0ad00d0832f830166533c000000c00c9e0c561804260044cf4500ff42b402a5b80090794b1000901bc4333d19df81c25f82e201a00dfd4e02cca68800c9e0c5e1804260000a16a00ff42b402a5b800910ad8ac00901bc433020cbe04000000c026ea3a42378b708488e144683e7208070b329a2003278300c021300290265e28012080605a300000032e14b397464111ffd008521ebc13131dc22009ba8e88f4c140aac460961d69
private def o71q2x76 : List Note := unpackNotes 39 588 92 26 581 582 0x65304063b93c69281a96017308c000000c0940a96e00c4515acf0b17182806b60b3f1f4000000c0540193c180601098091093fe600902a5b803127fcc90289e15a01a1065f06009ba8d8000001ab078083c046261f01d9bf6e003278300c02130120fcbd0c012054b700724c3b3304bf05c40342bc3c64013751d2b078083c046261f014ede0e003278300c02130004cbc500240181694052ce5b00000030111ffd08a4a0cafe12238510090409ba8e8083c041e018821a840000000602a0a40776150048214b397404111ffd008456bdec460961d69
private def o71q2x77 : List Note := unpackNotes 34 588 92 26 581 582 0x32982031dc9e34940d4b03c80ac000000604a00c9e0c6228ad67858b8c14035b021a840000000602a026ea3a01e020f04860937900480327831893fe648144f0ad00d00605a5014b396c000000c0447ff4561a0ff100af0f19004dd47403c041e0903645920090064f06352a9f28c25f82e201a5855f1b5014b39740223ffa01a0ff106c34cf348026ea3a01e020f0a82da404004820193c18040302d180000018f03a328a2292355780488e1440341a829a788000000605208079b40c460961d69
private def o71q2x78 : List Note := unpackNotes 30 588 92 26 580 581 0x350d880bb93c69281ac413982c800000181280327830261da382c5c60a01b50fac6ba000000602a026ea3a01e020f003645920090064f060661a590513c2b403428fe5c4052ce5b00000030111ffd00d07f88034cf348026ea3a01e020f005b48080090064f062a31b07204bf05c4034204204143852ce5d12088ffe808683fc4020835e6c0813751d020f010780e8c0942e0000006022303a328a34a9c4e4d6841add9d
private def o71q2x79 : List Note := unpackNotes 27 588 92 26 580 582 0x650d880bb93c69281a96035b0d4000000c09404dd474c498768e0b17182806b609117e4000000c05414b39740223ffa09002bd4a009013751d39330d2c8289e15a01a080d6b46071562b5e000000601d19452309cf740008408280a59cba0111ffd048476828004809ba8e888e085ec12fc17100d06423f62300482074651404273dd000c835112a00904111ffd00c8488bf2000000602a0850a780d6841add9d
private def o71q2x80 : List Note := unpackNotes 23 588 92 26 580 582 0x650d880bb93c69281a96035b0d4000000c094088ffe8c47d9c020b17182806b609117e4000000c054074651404e7ba0090c69ec60090223ffa292c56898289e15a01a080d6b46030eac12e00000065c0791300e8bae5ee171bdb82200e8ca2809cf74000d444a8024088ffe8264bc8fc812fc1710150407913000c80f6ec800d07418ec68d6841a9db5
private def o71q2x81 : List Note := unpackNotes 19 588 92 26 581 582 0x3286c405dc9e34940d4b063da14000000604a03a328a623ece01058b8c14035b0e6b534000000602a0eac132007913004823f62300480e8ca28e962b44c144f0ad00d05217d5a100000018048212493cc043dc657008473b7d0b0eac132007913004824d0aa00486074651444ec55f4e980319dd9
private def o71q2x82 : List Note := unpackNotes 18 588 92 25 580 69 0x35d249497278d25035882db386000000604a507465142aa776402c5c60a01b106b5df8000000c054a3ab04c8503c89802849a154009283a328a166933180289e15202a12493cc0f7195c0018b5003ab04c803c898006919f000903a328a093d2d8e980319dd9
private def o71q2x83 : List Note := unpackNotes 17 588 92 25 580 70 0x32e924a4b93c69281a960b6ce180000018128a07913014a4efef42c5c60a01ad835aefc000000602a289249e60a3dc657048e7aa92009140f22600d5266300513c2a405411a2ad090dc6fa802424927981ee32b80c831f600901e44c00679732e980319dd9
private def o71q2x84 : List Note := unpackNotes 14 588 92 25 581 70 0x197492525c9e34940d4b105b640000000c094512493cc95277f7a162e30500d24a8b0f400000030156c7eb7150508d1568141b8df50048a24927988c6c0e508289e15204a08d1568017a34e00909249e60679732e980319dd9
private def o71q2x85 : List Note := unpackNotes 11 588 92 25 580 69 0xcba49292e4f1a4a06ab105b640000000c094a11a2ad192ec54b058b8c14034a54587a000000180a8124cc70379bc10f34fa9ac012508d15686ec2defa0513c2a40c521e723ee980319ddd
private def o71q2x86 : List Note := unpackNotes 10 588 92 25 580 69 0x1ae1467db93c69281ac431b142000000302528468ab425580c0a162e30500d017742c000000602a049331c0de6f040cc42e1d0049423455a131a31d8fdcf3c1e0d
private def o71q2x87 : List Note := unpackNotes 9 588 92 25 580 69 0x3535526b7278d2503588b7129a000000604a508d15682cd8f188058b8c0408409266381bcde0806de71a0090468ab408cf748fdcf3c1e0d
private def o71q2x88 : List Note := unpackNotes 9 588 92 25 579 69 0xaa6aa4d6e4f1a4a06ab097dcac000000c094a092663917c59e7858b8c04084352e1180e69580002c2d6009024998e08cf748fdcf3c1e0d
private def o71q2x89 : List Note := unpackNotes 8 588 92 25 580 69 0x2a9aa935b93c69281aac25f72b000000302528734ac035a57576162e30102103cd3f624275c6600d0734ac00410520fdcf3c1e0d
private def o71q2x90 : List Note := unpackNotes 7 588 92 25 580 69 0x114d549adc9e34940d4e190c180000001812941e69fb1b3df1ad6162e3010250275c6600d03cd3f60410520fdcf3c1e0d
private def o71q2x91 : List Note := unpackNotes 5 64 64 25 580 581 0x32618b6a8e67c6c90d1c402365011203cd3f6000477c6b5817178e00483a0eecf03fb9f3e00e8e
private def o71q2x92 : List Note := unpackNotes 4 588 64 25 580 3 0x8618b6a8e67c6c901a91008d940409528c571c001289723c44ffd6e0e41
private def o71q2x93 : List Note := unpackNotes 4 588 64 24 579 68 0x9618b6a8e67c6c901a816429c0204a7d736d00089723c44ffd6e0e41
private def o71q2x94 : List Note := unpackNotes 4 588 64 24 579 68 0xd26f1f98e67c6c901a8d423260204a7d736d00089723c44ffd6e0e41
private def o71q2x95 : List Note := unpackNotes 4 588 64 24 579 68 0x926f1f98e67c6c901a8cf36400204a149d1300089723c44ffd6e0e41
private def o71q2x96 : List Note := unpackNotes 4 588 64 24 579 68 0xd140c698e67c6c901a883a0000204a149d1300089723c44ffd6e0e41
private def o71q2x97 : List Note := unpackNotes 4 588 64 24 579 68 0xd3e00140e67c6c901a8c491f60204a149d1300089723c44ffd6e0e41
private def o71q2x98 : List Note := unpackNotes 4 588 64 24 579 68 0x93e00140e67c6c901a81cfb9a0204a15488380089723c44ffd6e0e41
private def o71q2x99 : List Note := unpackNotes 3 64 349 23 580 67 0x57c0028393c6928d039f734249bdc26913fd6c10ea2
private def o71q2x100 : List Note := unpackNotes 2 11 28 23 580 2 0x13e00141c9e34901a26831b344ff5af734
private def o71q2x101 : List Note := unpackNotes 2 11 28 24 579 2 0x950cb9c7278d2406811fee044ff5af734
private def o71q2x102 : List Note := unpackNotes 1 11 28 24 3 579 0x26631c7619d8f874e
private def o71q2x103 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874e
private def o71q2x104 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874e
private def o71q2x105 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874e
private def o71q2x106 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874e
private def o71q2x107 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874e
private def o71q2x108 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874e
private def o71q2x109 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874e
private def o71q2x110 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874e
private def o71q2x111 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874e
private def o71q2x112 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874e
private def o71q2x113 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874e
private def o71q2x114 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874e
private def o71q2x115 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874e
private def o71q2x116 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874e
private def o71q2x117 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874e
private def o71q2x118 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874e
private def o71q2x119 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874e
private def o71q2x120 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874e
private def o71q2x121 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874e
private def o71q2x122 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874e
private def o71q2x123 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874e
private def o71q2x124 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874e
private def o71q2x125 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874e
private def o71q2x126 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874e
private def o71q2x127 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874e
private def o71q2x128 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874e
private def o71q2x129 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874e
private def o71q2x130 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874e
private def o71q2x131 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f874e
def plan71q2 : List Round := [(10,o71q2x0),(61,o71q2x1),(119,o71q2x2),(348,o71q2x3),(543,o71q2x4),(1166,o71q2x5),(2947,o71q2x6),(3848,o71q2x7),(7809,o71q2x8),(11774,o71q2x9),(14245,o71q2x10),(20332,o71q2x11),(32877,o71q2x12),(50489,o71q2x13),(57691,o71q2x14),(83963,o71q2x15),(105882,o71q2x16),(118326,o71q2x17),(162292,o71q2x18),(197743,o71q2x19),(261426,o71q2x20),(368872,o71q2x21),(433585,o71q2x22),(468962,o71q2x23),(546165,o71q2x24),(588159,o71q2x25),(679364,o71q2x26),(1083936,o71q2x27),(1227083,o71q2x28),(1467814,o71q2x29),(1555421,o71q2x30),(2053685,o71q2x31),(2166190,o71q2x32),(2531555,o71q2x33),(2941299,o71q2x34),(3240818,o71q2x35),(3732271,o71q2x36),(4277607,o71q2x37),(4472013,o71q2x38),(5545264,o71q2x39),(5781200,o71q2x40),(6275577,o71q2x41),(6534330,o71q2x42),(8258831,o71q2x43),(10304056,o71q2x44),(11063491,o71q2x45),(11458577,o71q2x46),(12280398,o71q2x47),(13595036,o71q2x48),(14055844,o71q2x49),(16538025,o71q2x50),(18176960,o71q2x51),(19934794,o71q2x52),(21817143,o71q2x53),(22473252,o71q2x54),(24530581,o71q2x55),(25978498,o71q2x56),(26726033,o71q2x57),(30708545,o71q2x58),(37011975,o71q2x59),(38978966,o71q2x60),(39991354,o71q2x61),(42075163,o71q2x62),(50015053,o71q2x63),(53741324,o71q2x64),(60409697,o71q2x65),(61814515,o71q2x66),(64697512,o71q2x67),(69209634,o71q2x68),(75588028,o71q2x69),(80653661,o71q2x70),(85969737,o71q2x71),(89656928,o71q2x72),(95408521,o71q2x73),(103502487,o71q2x74),(107737340,o71q2x75),(116595554,o71q2x76),(128423603,o71q2x77),(130893217,o71q2x78),(143779788,o71q2x79),(146467188,o71q2x80),(154755766,o71q2x81),(160473625,o71q2x82),(169345680,o71q2x83),(181741270,o71q2x84),(188188231,o71q2x85),(191475284,o71q2x86),(198178383,o71q2x87),(219346552,o71q2x88),(234371394,o71q2x89),(242166869,o71q2x90),(258339575,o71q2x91),(266723142,o71q2x92),(279679019,o71q2x93),(307000902,o71q2x94),(311742141,o71q2x95),(356925699,o71q2x96),(373025107,o71q2x97),(401060175,o71q2x98),(418622279,o71q2x99),(436754938,o71q2x100),(442928057,o71q2x101),(461840496,o71q2x102),(494699149,o71q2x103),(515237580,o71q2x104),(536408990,o71q2x105),(543609010,o71q2x106),(565644440,o71q2x107),(588343089,o71q2x108),(603850478,o71q2x109),(611718133,o71q2x110),(660550758,o71q2x111),(703429984,o71q2x112),(712250315,o71q2x113),(730139562,o71q2x114),(757602647,o71q2x115),(785833279,o71q2x116),(795416501,o71q2x117),(854769496,o71q2x118),(875272801,o71q2x119),(906716613,o71q2x120),(949950439,o71q2x121),(1006145595,o71q2x122),(1052867449,o71q2x123),(1113536148,o71q2x124),(1163928766,o71q2x125),(1202831123,o71q2x126),(1242700611,o71q2x127),(1269825410,o71q2x128),(1325404700,o71q2x129),(1368271485,o71q2x130),(1397421386,o71q2x131)]
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good6q2 : Segment.Describes 6 13 1330644130 1417710524 12 (result 6 13 plan6q2).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good71q2 : Segment.Describes 71 13 1330644130 1417710524 12 (result 71 13 plan71q2).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem value2 : ones 6697415 (unionWord (result 6 13 plan6q2).2 (result 71 13 plan71q2).2)=6682928 := by decide +kernel
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Split87
open Net Net.Local Finset
open scoped Classical
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem actual2 : ((range 6697415).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(1330644130+(13*i+2))+87))).card=6682928 := by
  calc
    _ = _ := Segment.class_count (M:=13) (L:=1330644130) (R:=1417710524) (t:=2) (j:=6) (k:=71) (r:=87) (len:=6697415)
      (by decide) (by decide) good6q2 good71q2 (by decide +kernel) (by intro i h;omega)
      (by decide) (by decide +kernel) (by decide)
    _ = _ := value2
end PrimeFourthUniversal.Cross.Split87
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1.H1 := OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H1_R1.main PrimeFourthUniversal.Cross.Split87.actual0 PrimeFourthUniversal.Cross.Split87.actual1 PrimeFourthUniversal.Cross.Split87.actual2
