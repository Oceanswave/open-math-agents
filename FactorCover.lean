import PickFive
namespace PowerfulEuclid.Five
def candidates : List ℕ := [17, 41, 73, 89, 97, 113, 137, 193, 233, 241, 257, 281, 313, 337, 353, 401, 409, 433, 449, 457, 521, 569, 577, 593, 601, 617, 641, 673, 761, 769]
def divs (xs : List ℕ) (cap : ℕ) : List ℕ := xs.flatMap fun a =>
  if a*a*a*a*a>cap then [] else xs.flatMap fun b =>
    if a≥b || a*b*b*b*b>cap then [] else xs.flatMap fun c =>
      if b≥c || a*b*c*c*c>cap then [] else xs.filterMap fun d =>
        if c<d ∧ a*b*c*d*d≤cap then some (a*b*c*d) else none

theorem contains {a b c d cap : ℕ} {xs : List ℕ}
    (aa : a∈xs) (bb : b∈xs) (cc : c∈xs) (dd : d∈xs)
    (ab : a<b) (bc : b<c) (cd : c<d) (bound : a*b*c*d*d≤cap) : a*b*c*d∈divs xs cap := by
  have mono {v w x y z : ℕ} (h1 : v≤a) (h2 : w≤b) (h3 : x≤c) (h4 : y≤d) (h5 : z≤d) :
      v*w*x*y*z≤cap := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5).trans bound
  have one := mono (le_refl a) ab.le (ab.trans bc).le (ab.trans (bc.trans cd)).le (ab.trans (bc.trans cd)).le
  have two := mono (le_refl a) (le_refl b) bc.le (bc.trans cd).le (bc.trans cd).le
  have three := mono (le_refl a) (le_refl b) (le_refl c) cd.le cd.le
  apply List.mem_flatMap.mpr
  refine ⟨a,aa,?_⟩
  simp only [not_lt_of_ge one,if_false]
  apply List.mem_flatMap.mpr
  refine ⟨b,bb,?_⟩
  simp only [not_le.mpr ab,not_lt_of_ge two,decide_false,Bool.false_or,Bool.false_eq_true,if_false]
  apply List.mem_flatMap.mpr
  refine ⟨c,cc,?_⟩
  simp only [not_le.mpr bc,not_lt_of_ge three,decide_false,Bool.false_or,Bool.false_eq_true,if_false]
  exact List.mem_filterMap.mpr ⟨d,dd,by simp [cd,bound]⟩

private theorem block0 : ∀ x : Fin 64, (64*0+x.val).Prime → (64*0+x.val)%8=1 → 64*0+x.val≤800 → 64*0+x.val∈candidates := by decide +kernel
private theorem block1 : ∀ x : Fin 64, (64*1+x.val).Prime → (64*1+x.val)%8=1 → 64*1+x.val≤800 → 64*1+x.val∈candidates := by decide +kernel
private theorem block2 : ∀ x : Fin 64, (64*2+x.val).Prime → (64*2+x.val)%8=1 → 64*2+x.val≤800 → 64*2+x.val∈candidates := by decide +kernel
private theorem block3 : ∀ x : Fin 64, (64*3+x.val).Prime → (64*3+x.val)%8=1 → 64*3+x.val≤800 → 64*3+x.val∈candidates := by decide +kernel
private theorem block4 : ∀ x : Fin 64, (64*4+x.val).Prime → (64*4+x.val)%8=1 → 64*4+x.val≤800 → 64*4+x.val∈candidates := by decide +kernel
private theorem block5 : ∀ x : Fin 64, (64*5+x.val).Prime → (64*5+x.val)%8=1 → 64*5+x.val≤800 → 64*5+x.val∈candidates := by decide +kernel
private theorem block6 : ∀ x : Fin 64, (64*6+x.val).Prime → (64*6+x.val)%8=1 → 64*6+x.val≤800 → 64*6+x.val∈candidates := by decide +kernel
private theorem block7 : ∀ x : Fin 64, (64*7+x.val).Prime → (64*7+x.val)%8=1 → 64*7+x.val≤800 → 64*7+x.val∈candidates := by decide +kernel
private theorem block8 : ∀ x : Fin 64, (64*8+x.val).Prime → (64*8+x.val)%8=1 → 64*8+x.val≤800 → 64*8+x.val∈candidates := by decide +kernel
private theorem block9 : ∀ x : Fin 64, (64*9+x.val).Prime → (64*9+x.val)%8=1 → 64*9+x.val≤800 → 64*9+x.val∈candidates := by decide +kernel
private theorem block10 : ∀ x : Fin 64, (64*10+x.val).Prime → (64*10+x.val)%8=1 → 64*10+x.val≤800 → 64*10+x.val∈candidates := by decide +kernel
private theorem block11 : ∀ x : Fin 64, (64*11+x.val).Prime → (64*11+x.val)%8=1 → 64*11+x.val≤800 → 64*11+x.val∈candidates := by decide +kernel
private theorem block12 : ∀ x : Fin 64, (64*12+x.val).Prime → (64*12+x.val)%8=1 → 64*12+x.val≤800 → 64*12+x.val∈candidates := by decide +kernel
theorem listed {p : ℕ} (g : Good p) (bound : p≤800) : p∈candidates := by
  let b : Fin 13 := ⟨p/64,by omega⟩
  let j : Fin 64 := ⟨p%64,by omega⟩
  have all : ∀ i : Fin 13, ∀ x : Fin 64, (64*i.val+x.val).Prime → (64*i.val+x.val)%8=1 →
      64*i.val+x.val≤800 → 64*i.val+x.val∈candidates := by
    intro i
    fin_cases i
    · exact block0
    · exact block1
    · exact block2
    · exact block3
    · exact block4
    · exact block5
    · exact block6
    · exact block7
    · exact block8
    · exact block9
    · exact block10
    · exact block11
    · exact block12
  have e : 64*b.val+j.val=p := Nat.div_add_mod _ _
  exact e ▸ all b j (e ▸ g.1) (e ▸ g.2) (e ▸ bound)
def divisors : List ℕ := [4528409, 4935457, 5749553, 6970697, 9820033, 11855273, 12262321, 13076417, 14297561, 15925753, 17146897, 17960993, 20403281, 20810329, 22031473, 22845569, 23252617, 26509001, 28951289, 29358337, 30172433, 30579481, 31393577, 32614721, 34242913, 38720441, 6017201, 7009729, 8498521, 11972369, 14453689, 14949953, 15942481, 17431273, 19416329, 20905121, 21897649, 24875233, 25371497, 26860289, 27852817, 28349081, 32319193, 35296777, 35793041, 36785569, 37281833, 38274361, 39763153, 41748209, 7639817, 9262433, 13048537, 15752897, 16293769, 17375513, 18998129, 21161617, 22784233, 23865977, 27111209, 27652081, 29274697, 30356441, 30897313, 35224289, 38469521, 39010393, 40092137, 40633009, 41714753, 43337369, 10790257, 15200873, 18351313, 18981401, 20241577, 22131841, 24652193, 26542457, 27802633, 31583161, 32213249, 34103513, 35363689, 35993777, 41034481, 44815009, 45445097, 46705273, 47335361, 48595537, 18429377, 22248937, 23012849, 24540673, 26832409, 29888057, 32179793, 33707617, 38291089, 39055001, 41346737, 42874561, 43638473, 49749769, 31343393, 32419561, 34571897, 37800401, 42105073, 45333577, 47485913, 53942921, 55019089, 58247593, 60399929, 61476097, 39138641, 41737057, 45634681, 50831513, 54729137, 57327553, 65122801, 66422009, 43170089, 47201537, 52576801, 56608249, 59295881, 67358777, 68702593, 50335249, 56067377, 60366473, 63232537, 71830729, 73263761, 61303241, 66003809, 69137521, 73520257, 77010833, 82915817, 10713553, 12480737, 15131513, 21316657, 25734617, 26618209, 28385393, 31036169, 34570537, 37221313, 38988497, 44290049, 45173641, 47824417, 49591601, 50475193, 57543929, 13602601, 16491649, 23232761, 28047841, 29010857, 30936889, 33825937, 37678001, 40567049, 42493081, 48271177, 49234193, 52123241, 54049273, 55012289, 19211921, 27064969, 32674289, 33796153, 36039881, 39405473, 43892929, 47258521, 49502249, 56233433, 57355297, 60720889, 62964617, 64086481, 32813281, 39613961, 40974097, 43694369, 47774777, 53215321, 57295729, 60016001, 68176817, 69536953, 55806529, 57722633, 61554841, 67303153, 74967569, 80715881, 84548089, 69685873, 74312321, 81251993, 90504889, 76863817, 84041761, 93612353, 89621297, 16583993, 20106257, 28324873, 34195313, 35369401, 37717577, 41239841, 45936193, 49458457, 51806633, 58851161, 60025249, 63547513, 65895689, 23422753, 32997017, 39835777, 41203529, 43939033, 48042289, 53513297, 57616553, 60352057, 68558569, 69926321, 40005233, 48296473, 49954721, 53271217, 58245961, 64878953, 69853697, 73170193, 68038097, 70374169, 75046313, 82054529, 91398817, 84959489, 90599953, 99060649, 93710681, 102461873, 25528169, 35963041, 43416521, 44907217, 47888609, 52360697, 58323481, 62795569, 65776961, 74721137, 43601209, 52637729, 54445033, 58059641, 63481553, 70710769, 76132681, 79747289, 74153881, 76699937, 81792049, 89430217, 92596297, 98743769, 102134113, 50793161, 61320241, 63425657, 67636489, 73952737, 82374401, 88690649, 86385449, 89351473, 95283521, 104181593, 107869913, 115031401, 104732801, 108328777, 115520729, 25838569, 30100601, 36493649, 51410761, 62065841, 64196857, 68458889, 74851937, 83376001, 32806273, 39773977, 56031953, 67644793, 69967361, 74612497, 81580201, 90870473, 46334633, 65274337, 78802697, 81508369, 86919713, 95036729, 79137913, 95539553, 98819881, 105380537, 39996689, 48491561, 68312929, 82471049, 85302673, 90965921, 99460793, 56490169, 79581041, 96074521, 99373217, 105970609, 96483209, 116479729, 120479033, 61567937, 86734393, 104710433, 108305641, 115496057, 105155857, 126949817, 122501153, 71213617, 86338633, 121630337, 100580057, 141693073, 109620961, 154429529, 133647473]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem table : divs candidates 30071232849=divisors := by decide +kernel
theorem chosen {b : ℕ} (many : 5≤b.primeFactors.card) (pos : 0<b) (top : b≤30071232849)
    (primes : ∀ p∈b.primeFactors,p%8=1) : ∃ D∈divisors,D∣b := by
  obtain ⟨a,c,d,e,f,ha,hc,hd,he,ac,cd,de,ef,dv⟩ := pick many primes
  obtain ⟨ecap,wcap⟩ := bound pos top ha hc hd ac cd de ef dv
  have hit := contains (listed ha (by omega)) (listed hc (by omega)) (listed hd (by omega)) (listed he ecap) ac cd de wcap
  exact ⟨_,table ▸ hit,(dvd_mul_right _ _).trans dv⟩
end PowerfulEuclid.Five
