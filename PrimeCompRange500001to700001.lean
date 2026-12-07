import PrimeComp62500x192
import PrimeComp62692x192
import PrimeComp62884x192
import PrimeComp63076x192
import PrimeComp63268x192
import PrimeComp63460x192
import PrimeComp63652x192
import PrimeComp63844x192
import PrimeComp64036x192
import PrimeComp64228x192
import PrimeComp64420x192
import PrimeComp64612x192
import PrimeComp64804x192
import PrimeComp64996x192
import PrimeComp65188x192
import PrimeComp65380x192
import PrimeComp65572x192
import PrimeComp65764x192
import PrimeComp65956x192
import PrimeComp66148x192
import PrimeComp66340x192
import PrimeComp66532x192
import PrimeComp66724x192
import PrimeComp66916x192
import PrimeComp67108x192
import PrimeComp67300x192
import PrimeComp67492x192
import PrimeComp67684x192
import PrimeComp67876x192
import PrimeComp68068x192
import PrimeComp68260x192
import PrimeComp68452x192
import PrimeComp68644x192
import PrimeComp68836x192
import PrimeComp69028x192
import PrimeComp69220x192
import PrimeComp69412x192
import PrimeComp69604x192
import PrimeComp69796x192
import PrimeComp69988x192
import PrimeComp70180x192
import PrimeComp70372x192
import PrimeComp70564x192
import PrimeComp70756x192
import PrimeComp70948x192
import PrimeComp71140x192
import PrimeComp71332x192
import PrimeComp71524x192
import PrimeComp71716x192
import PrimeComp71908x192
import PrimeComp72100x192
import PrimeComp72292x192
import PrimeComp72484x192
import PrimeComp72676x192
import PrimeComp72868x192
import PrimeComp73060x192
import PrimeComp73252x192
import PrimeComp73444x192
import PrimeComp73636x192
import PrimeComp73828x192
import PrimeComp74020x192
import PrimeComp74212x192
import PrimeComp74404x192
import PrimeComp74596x192
import PrimeComp74788x192
import PrimeComp74980x192
import PrimeComp75172x192
import PrimeComp75364x192
import PrimeComp75556x192
import PrimeComp75748x192
import PrimeComp75940x192
import PrimeComp76132x192
import PrimeComp76324x192
import PrimeComp76516x192
import PrimeComp76708x192
import PrimeComp76900x192
import PrimeComp77092x192
import PrimeComp77284x192
import PrimeComp77476x192
import PrimeComp77668x192
import PrimeComp77860x192
import PrimeComp78052x192
import PrimeComp78244x192
import PrimeComp78436x192
import PrimeComp78628x192
import PrimeComp78820x192
import PrimeComp79012x192
import PrimeComp79204x192
import PrimeComp79396x192
import PrimeComp79588x192
import PrimeComp79780x192
import PrimeComp79972x192
import PrimeComp80164x192
import PrimeComp80356x192
import PrimeComp80548x192
import PrimeComp80740x192
import PrimeComp80932x192
import PrimeComp81124x192
import PrimeComp81316x192
import PrimeComp81508x192
import PrimeComp81700x192
import PrimeComp81892x192
import PrimeComp82084x192
import PrimeComp82276x192
import PrimeComp82468x192
import PrimeComp82660x192
import PrimeComp82852x192
import PrimeComp83044x192
import PrimeComp83236x192
import PrimeComp83428x192
import PrimeComp83620x192
import PrimeComp83812x192
import PrimeComp84004x192
import PrimeComp84196x192
import PrimeComp84388x192
import PrimeComp84580x192
import PrimeComp84772x192
import PrimeComp84964x192
import PrimeComp85156x192
import PrimeComp85348x192
import PrimeComp85540x192
import PrimeComp85732x192
import PrimeComp85924x192
import PrimeComp86116x192
import PrimeComp86308x192
import PrimeComp86500x192
import PrimeComp86692x192
import PrimeComp86884x192
import PrimeComp87076x192
import PrimeComp87268x192
import PrimeComp87460x40
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private theorem part62500to62884 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 500001≤d) (hi : d<503073) : ExcludesThrough 8192 d := by
  by_cases lt : d<501537
  · exact primeComp62500 pr mod lo lt
  · exact primeComp62692 pr mod (by omega) hi
private theorem part62884to63268 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 503073≤d) (hi : d<506145) : ExcludesThrough 8192 d := by
  by_cases lt : d<504609
  · exact primeComp62884 pr mod lo lt
  · exact primeComp63076 pr mod (by omega) hi
private theorem part62500to63268 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 500001≤d) (hi : d<506145) : ExcludesThrough 8192 d := by
  by_cases lt : d<503073
  · exact part62500to62884 pr mod lo lt
  · exact part62884to63268 pr mod (by omega) hi
private theorem part63268to63652 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 506145≤d) (hi : d<509217) : ExcludesThrough 8192 d := by
  by_cases lt : d<507681
  · exact primeComp63268 pr mod lo lt
  · exact primeComp63460 pr mod (by omega) hi
private theorem part63652to64036 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 509217≤d) (hi : d<512289) : ExcludesThrough 8192 d := by
  by_cases lt : d<510753
  · exact primeComp63652 pr mod lo lt
  · exact primeComp63844 pr mod (by omega) hi
private theorem part63268to64036 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 506145≤d) (hi : d<512289) : ExcludesThrough 8192 d := by
  by_cases lt : d<509217
  · exact part63268to63652 pr mod lo lt
  · exact part63652to64036 pr mod (by omega) hi
private theorem part62500to64036 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 500001≤d) (hi : d<512289) : ExcludesThrough 8192 d := by
  by_cases lt : d<506145
  · exact part62500to63268 pr mod lo lt
  · exact part63268to64036 pr mod (by omega) hi
private theorem part64036to64420 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 512289≤d) (hi : d<515361) : ExcludesThrough 8192 d := by
  by_cases lt : d<513825
  · exact primeComp64036 pr mod lo lt
  · exact primeComp64228 pr mod (by omega) hi
private theorem part64420to64804 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 515361≤d) (hi : d<518433) : ExcludesThrough 8192 d := by
  by_cases lt : d<516897
  · exact primeComp64420 pr mod lo lt
  · exact primeComp64612 pr mod (by omega) hi
private theorem part64036to64804 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 512289≤d) (hi : d<518433) : ExcludesThrough 8192 d := by
  by_cases lt : d<515361
  · exact part64036to64420 pr mod lo lt
  · exact part64420to64804 pr mod (by omega) hi
private theorem part64804to65188 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 518433≤d) (hi : d<521505) : ExcludesThrough 8192 d := by
  by_cases lt : d<519969
  · exact primeComp64804 pr mod lo lt
  · exact primeComp64996 pr mod (by omega) hi
private theorem part65188to65572 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 521505≤d) (hi : d<524577) : ExcludesThrough 8192 d := by
  by_cases lt : d<523041
  · exact primeComp65188 pr mod lo lt
  · exact primeComp65380 pr mod (by omega) hi
private theorem part64804to65572 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 518433≤d) (hi : d<524577) : ExcludesThrough 8192 d := by
  by_cases lt : d<521505
  · exact part64804to65188 pr mod lo lt
  · exact part65188to65572 pr mod (by omega) hi
private theorem part64036to65572 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 512289≤d) (hi : d<524577) : ExcludesThrough 8192 d := by
  by_cases lt : d<518433
  · exact part64036to64804 pr mod lo lt
  · exact part64804to65572 pr mod (by omega) hi
private theorem part62500to65572 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 500001≤d) (hi : d<524577) : ExcludesThrough 8192 d := by
  by_cases lt : d<512289
  · exact part62500to64036 pr mod lo lt
  · exact part64036to65572 pr mod (by omega) hi
private theorem part65572to65956 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 524577≤d) (hi : d<527649) : ExcludesThrough 8192 d := by
  by_cases lt : d<526113
  · exact primeComp65572 pr mod lo lt
  · exact primeComp65764 pr mod (by omega) hi
private theorem part65956to66340 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 527649≤d) (hi : d<530721) : ExcludesThrough 8192 d := by
  by_cases lt : d<529185
  · exact primeComp65956 pr mod lo lt
  · exact primeComp66148 pr mod (by omega) hi
private theorem part65572to66340 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 524577≤d) (hi : d<530721) : ExcludesThrough 8192 d := by
  by_cases lt : d<527649
  · exact part65572to65956 pr mod lo lt
  · exact part65956to66340 pr mod (by omega) hi
private theorem part66340to66724 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 530721≤d) (hi : d<533793) : ExcludesThrough 8192 d := by
  by_cases lt : d<532257
  · exact primeComp66340 pr mod lo lt
  · exact primeComp66532 pr mod (by omega) hi
private theorem part66724to67108 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 533793≤d) (hi : d<536865) : ExcludesThrough 8192 d := by
  by_cases lt : d<535329
  · exact primeComp66724 pr mod lo lt
  · exact primeComp66916 pr mod (by omega) hi
private theorem part66340to67108 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 530721≤d) (hi : d<536865) : ExcludesThrough 8192 d := by
  by_cases lt : d<533793
  · exact part66340to66724 pr mod lo lt
  · exact part66724to67108 pr mod (by omega) hi
private theorem part65572to67108 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 524577≤d) (hi : d<536865) : ExcludesThrough 8192 d := by
  by_cases lt : d<530721
  · exact part65572to66340 pr mod lo lt
  · exact part66340to67108 pr mod (by omega) hi
private theorem part67108to67492 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 536865≤d) (hi : d<539937) : ExcludesThrough 8192 d := by
  by_cases lt : d<538401
  · exact primeComp67108 pr mod lo lt
  · exact primeComp67300 pr mod (by omega) hi
private theorem part67492to67876 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 539937≤d) (hi : d<543009) : ExcludesThrough 8192 d := by
  by_cases lt : d<541473
  · exact primeComp67492 pr mod lo lt
  · exact primeComp67684 pr mod (by omega) hi
private theorem part67108to67876 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 536865≤d) (hi : d<543009) : ExcludesThrough 8192 d := by
  by_cases lt : d<539937
  · exact part67108to67492 pr mod lo lt
  · exact part67492to67876 pr mod (by omega) hi
private theorem part67876to68260 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 543009≤d) (hi : d<546081) : ExcludesThrough 8192 d := by
  by_cases lt : d<544545
  · exact primeComp67876 pr mod lo lt
  · exact primeComp68068 pr mod (by omega) hi
private theorem part68260to68644 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 546081≤d) (hi : d<549153) : ExcludesThrough 8192 d := by
  by_cases lt : d<547617
  · exact primeComp68260 pr mod lo lt
  · exact primeComp68452 pr mod (by omega) hi
private theorem part67876to68644 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 543009≤d) (hi : d<549153) : ExcludesThrough 8192 d := by
  by_cases lt : d<546081
  · exact part67876to68260 pr mod lo lt
  · exact part68260to68644 pr mod (by omega) hi
private theorem part67108to68644 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 536865≤d) (hi : d<549153) : ExcludesThrough 8192 d := by
  by_cases lt : d<543009
  · exact part67108to67876 pr mod lo lt
  · exact part67876to68644 pr mod (by omega) hi
private theorem part65572to68644 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 524577≤d) (hi : d<549153) : ExcludesThrough 8192 d := by
  by_cases lt : d<536865
  · exact part65572to67108 pr mod lo lt
  · exact part67108to68644 pr mod (by omega) hi
private theorem part62500to68644 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 500001≤d) (hi : d<549153) : ExcludesThrough 8192 d := by
  by_cases lt : d<524577
  · exact part62500to65572 pr mod lo lt
  · exact part65572to68644 pr mod (by omega) hi
private theorem part68644to69028 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 549153≤d) (hi : d<552225) : ExcludesThrough 8192 d := by
  by_cases lt : d<550689
  · exact primeComp68644 pr mod lo lt
  · exact primeComp68836 pr mod (by omega) hi
private theorem part69028to69412 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 552225≤d) (hi : d<555297) : ExcludesThrough 8192 d := by
  by_cases lt : d<553761
  · exact primeComp69028 pr mod lo lt
  · exact primeComp69220 pr mod (by omega) hi
private theorem part68644to69412 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 549153≤d) (hi : d<555297) : ExcludesThrough 8192 d := by
  by_cases lt : d<552225
  · exact part68644to69028 pr mod lo lt
  · exact part69028to69412 pr mod (by omega) hi
private theorem part69412to69796 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 555297≤d) (hi : d<558369) : ExcludesThrough 8192 d := by
  by_cases lt : d<556833
  · exact primeComp69412 pr mod lo lt
  · exact primeComp69604 pr mod (by omega) hi
private theorem part69796to70180 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 558369≤d) (hi : d<561441) : ExcludesThrough 8192 d := by
  by_cases lt : d<559905
  · exact primeComp69796 pr mod lo lt
  · exact primeComp69988 pr mod (by omega) hi
private theorem part69412to70180 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 555297≤d) (hi : d<561441) : ExcludesThrough 8192 d := by
  by_cases lt : d<558369
  · exact part69412to69796 pr mod lo lt
  · exact part69796to70180 pr mod (by omega) hi
private theorem part68644to70180 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 549153≤d) (hi : d<561441) : ExcludesThrough 8192 d := by
  by_cases lt : d<555297
  · exact part68644to69412 pr mod lo lt
  · exact part69412to70180 pr mod (by omega) hi
private theorem part70180to70564 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 561441≤d) (hi : d<564513) : ExcludesThrough 8192 d := by
  by_cases lt : d<562977
  · exact primeComp70180 pr mod lo lt
  · exact primeComp70372 pr mod (by omega) hi
private theorem part70564to70948 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 564513≤d) (hi : d<567585) : ExcludesThrough 8192 d := by
  by_cases lt : d<566049
  · exact primeComp70564 pr mod lo lt
  · exact primeComp70756 pr mod (by omega) hi
private theorem part70180to70948 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 561441≤d) (hi : d<567585) : ExcludesThrough 8192 d := by
  by_cases lt : d<564513
  · exact part70180to70564 pr mod lo lt
  · exact part70564to70948 pr mod (by omega) hi
private theorem part70948to71332 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 567585≤d) (hi : d<570657) : ExcludesThrough 8192 d := by
  by_cases lt : d<569121
  · exact primeComp70948 pr mod lo lt
  · exact primeComp71140 pr mod (by omega) hi
private theorem part71332to71716 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 570657≤d) (hi : d<573729) : ExcludesThrough 8192 d := by
  by_cases lt : d<572193
  · exact primeComp71332 pr mod lo lt
  · exact primeComp71524 pr mod (by omega) hi
private theorem part70948to71716 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 567585≤d) (hi : d<573729) : ExcludesThrough 8192 d := by
  by_cases lt : d<570657
  · exact part70948to71332 pr mod lo lt
  · exact part71332to71716 pr mod (by omega) hi
private theorem part70180to71716 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 561441≤d) (hi : d<573729) : ExcludesThrough 8192 d := by
  by_cases lt : d<567585
  · exact part70180to70948 pr mod lo lt
  · exact part70948to71716 pr mod (by omega) hi
private theorem part68644to71716 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 549153≤d) (hi : d<573729) : ExcludesThrough 8192 d := by
  by_cases lt : d<561441
  · exact part68644to70180 pr mod lo lt
  · exact part70180to71716 pr mod (by omega) hi
private theorem part71716to72100 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 573729≤d) (hi : d<576801) : ExcludesThrough 8192 d := by
  by_cases lt : d<575265
  · exact primeComp71716 pr mod lo lt
  · exact primeComp71908 pr mod (by omega) hi
private theorem part72100to72484 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 576801≤d) (hi : d<579873) : ExcludesThrough 8192 d := by
  by_cases lt : d<578337
  · exact primeComp72100 pr mod lo lt
  · exact primeComp72292 pr mod (by omega) hi
private theorem part71716to72484 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 573729≤d) (hi : d<579873) : ExcludesThrough 8192 d := by
  by_cases lt : d<576801
  · exact part71716to72100 pr mod lo lt
  · exact part72100to72484 pr mod (by omega) hi
private theorem part72484to72868 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 579873≤d) (hi : d<582945) : ExcludesThrough 8192 d := by
  by_cases lt : d<581409
  · exact primeComp72484 pr mod lo lt
  · exact primeComp72676 pr mod (by omega) hi
private theorem part72868to73252 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 582945≤d) (hi : d<586017) : ExcludesThrough 8192 d := by
  by_cases lt : d<584481
  · exact primeComp72868 pr mod lo lt
  · exact primeComp73060 pr mod (by omega) hi
private theorem part72484to73252 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 579873≤d) (hi : d<586017) : ExcludesThrough 8192 d := by
  by_cases lt : d<582945
  · exact part72484to72868 pr mod lo lt
  · exact part72868to73252 pr mod (by omega) hi
private theorem part71716to73252 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 573729≤d) (hi : d<586017) : ExcludesThrough 8192 d := by
  by_cases lt : d<579873
  · exact part71716to72484 pr mod lo lt
  · exact part72484to73252 pr mod (by omega) hi
private theorem part73252to73636 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 586017≤d) (hi : d<589089) : ExcludesThrough 8192 d := by
  by_cases lt : d<587553
  · exact primeComp73252 pr mod lo lt
  · exact primeComp73444 pr mod (by omega) hi
private theorem part73636to74020 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 589089≤d) (hi : d<592161) : ExcludesThrough 8192 d := by
  by_cases lt : d<590625
  · exact primeComp73636 pr mod lo lt
  · exact primeComp73828 pr mod (by omega) hi
private theorem part73252to74020 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 586017≤d) (hi : d<592161) : ExcludesThrough 8192 d := by
  by_cases lt : d<589089
  · exact part73252to73636 pr mod lo lt
  · exact part73636to74020 pr mod (by omega) hi
private theorem part74020to74404 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 592161≤d) (hi : d<595233) : ExcludesThrough 8192 d := by
  by_cases lt : d<593697
  · exact primeComp74020 pr mod lo lt
  · exact primeComp74212 pr mod (by omega) hi
private theorem part74596to74980 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 596769≤d) (hi : d<599841) : ExcludesThrough 8192 d := by
  by_cases lt : d<598305
  · exact primeComp74596 pr mod lo lt
  · exact primeComp74788 pr mod (by omega) hi
private theorem part74404to74980 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 595233≤d) (hi : d<599841) : ExcludesThrough 8192 d := by
  by_cases lt : d<596769
  · exact primeComp74404 pr mod lo lt
  · exact part74596to74980 pr mod (by omega) hi
private theorem part74020to74980 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 592161≤d) (hi : d<599841) : ExcludesThrough 8192 d := by
  by_cases lt : d<595233
  · exact part74020to74404 pr mod lo lt
  · exact part74404to74980 pr mod (by omega) hi
private theorem part73252to74980 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 586017≤d) (hi : d<599841) : ExcludesThrough 8192 d := by
  by_cases lt : d<592161
  · exact part73252to74020 pr mod lo lt
  · exact part74020to74980 pr mod (by omega) hi
private theorem part71716to74980 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 573729≤d) (hi : d<599841) : ExcludesThrough 8192 d := by
  by_cases lt : d<586017
  · exact part71716to73252 pr mod lo lt
  · exact part73252to74980 pr mod (by omega) hi
private theorem part68644to74980 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 549153≤d) (hi : d<599841) : ExcludesThrough 8192 d := by
  by_cases lt : d<573729
  · exact part68644to71716 pr mod lo lt
  · exact part71716to74980 pr mod (by omega) hi
private theorem part62500to74980 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 500001≤d) (hi : d<599841) : ExcludesThrough 8192 d := by
  by_cases lt : d<549153
  · exact part62500to68644 pr mod lo lt
  · exact part68644to74980 pr mod (by omega) hi
private theorem part74980to75364 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 599841≤d) (hi : d<602913) : ExcludesThrough 8192 d := by
  by_cases lt : d<601377
  · exact primeComp74980 pr mod lo lt
  · exact primeComp75172 pr mod (by omega) hi
private theorem part75364to75748 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 602913≤d) (hi : d<605985) : ExcludesThrough 8192 d := by
  by_cases lt : d<604449
  · exact primeComp75364 pr mod lo lt
  · exact primeComp75556 pr mod (by omega) hi
private theorem part74980to75748 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 599841≤d) (hi : d<605985) : ExcludesThrough 8192 d := by
  by_cases lt : d<602913
  · exact part74980to75364 pr mod lo lt
  · exact part75364to75748 pr mod (by omega) hi
private theorem part75748to76132 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 605985≤d) (hi : d<609057) : ExcludesThrough 8192 d := by
  by_cases lt : d<607521
  · exact primeComp75748 pr mod lo lt
  · exact primeComp75940 pr mod (by omega) hi
private theorem part76132to76516 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 609057≤d) (hi : d<612129) : ExcludesThrough 8192 d := by
  by_cases lt : d<610593
  · exact primeComp76132 pr mod lo lt
  · exact primeComp76324 pr mod (by omega) hi
private theorem part75748to76516 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 605985≤d) (hi : d<612129) : ExcludesThrough 8192 d := by
  by_cases lt : d<609057
  · exact part75748to76132 pr mod lo lt
  · exact part76132to76516 pr mod (by omega) hi
private theorem part74980to76516 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 599841≤d) (hi : d<612129) : ExcludesThrough 8192 d := by
  by_cases lt : d<605985
  · exact part74980to75748 pr mod lo lt
  · exact part75748to76516 pr mod (by omega) hi
private theorem part76516to76900 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 612129≤d) (hi : d<615201) : ExcludesThrough 8192 d := by
  by_cases lt : d<613665
  · exact primeComp76516 pr mod lo lt
  · exact primeComp76708 pr mod (by omega) hi
private theorem part76900to77284 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 615201≤d) (hi : d<618273) : ExcludesThrough 8192 d := by
  by_cases lt : d<616737
  · exact primeComp76900 pr mod lo lt
  · exact primeComp77092 pr mod (by omega) hi
private theorem part76516to77284 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 612129≤d) (hi : d<618273) : ExcludesThrough 8192 d := by
  by_cases lt : d<615201
  · exact part76516to76900 pr mod lo lt
  · exact part76900to77284 pr mod (by omega) hi
private theorem part77284to77668 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 618273≤d) (hi : d<621345) : ExcludesThrough 8192 d := by
  by_cases lt : d<619809
  · exact primeComp77284 pr mod lo lt
  · exact primeComp77476 pr mod (by omega) hi
private theorem part77668to78052 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 621345≤d) (hi : d<624417) : ExcludesThrough 8192 d := by
  by_cases lt : d<622881
  · exact primeComp77668 pr mod lo lt
  · exact primeComp77860 pr mod (by omega) hi
private theorem part77284to78052 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 618273≤d) (hi : d<624417) : ExcludesThrough 8192 d := by
  by_cases lt : d<621345
  · exact part77284to77668 pr mod lo lt
  · exact part77668to78052 pr mod (by omega) hi
private theorem part76516to78052 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 612129≤d) (hi : d<624417) : ExcludesThrough 8192 d := by
  by_cases lt : d<618273
  · exact part76516to77284 pr mod lo lt
  · exact part77284to78052 pr mod (by omega) hi
private theorem part74980to78052 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 599841≤d) (hi : d<624417) : ExcludesThrough 8192 d := by
  by_cases lt : d<612129
  · exact part74980to76516 pr mod lo lt
  · exact part76516to78052 pr mod (by omega) hi
private theorem part78052to78436 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 624417≤d) (hi : d<627489) : ExcludesThrough 8192 d := by
  by_cases lt : d<625953
  · exact primeComp78052 pr mod lo lt
  · exact primeComp78244 pr mod (by omega) hi
private theorem part78436to78820 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 627489≤d) (hi : d<630561) : ExcludesThrough 8192 d := by
  by_cases lt : d<629025
  · exact primeComp78436 pr mod lo lt
  · exact primeComp78628 pr mod (by omega) hi
private theorem part78052to78820 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 624417≤d) (hi : d<630561) : ExcludesThrough 8192 d := by
  by_cases lt : d<627489
  · exact part78052to78436 pr mod lo lt
  · exact part78436to78820 pr mod (by omega) hi
private theorem part78820to79204 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 630561≤d) (hi : d<633633) : ExcludesThrough 8192 d := by
  by_cases lt : d<632097
  · exact primeComp78820 pr mod lo lt
  · exact primeComp79012 pr mod (by omega) hi
private theorem part79204to79588 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 633633≤d) (hi : d<636705) : ExcludesThrough 8192 d := by
  by_cases lt : d<635169
  · exact primeComp79204 pr mod lo lt
  · exact primeComp79396 pr mod (by omega) hi
private theorem part78820to79588 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 630561≤d) (hi : d<636705) : ExcludesThrough 8192 d := by
  by_cases lt : d<633633
  · exact part78820to79204 pr mod lo lt
  · exact part79204to79588 pr mod (by omega) hi
private theorem part78052to79588 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 624417≤d) (hi : d<636705) : ExcludesThrough 8192 d := by
  by_cases lt : d<630561
  · exact part78052to78820 pr mod lo lt
  · exact part78820to79588 pr mod (by omega) hi
private theorem part79588to79972 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 636705≤d) (hi : d<639777) : ExcludesThrough 8192 d := by
  by_cases lt : d<638241
  · exact primeComp79588 pr mod lo lt
  · exact primeComp79780 pr mod (by omega) hi
private theorem part79972to80356 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 639777≤d) (hi : d<642849) : ExcludesThrough 8192 d := by
  by_cases lt : d<641313
  · exact primeComp79972 pr mod lo lt
  · exact primeComp80164 pr mod (by omega) hi
private theorem part79588to80356 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 636705≤d) (hi : d<642849) : ExcludesThrough 8192 d := by
  by_cases lt : d<639777
  · exact part79588to79972 pr mod lo lt
  · exact part79972to80356 pr mod (by omega) hi
private theorem part80356to80740 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 642849≤d) (hi : d<645921) : ExcludesThrough 8192 d := by
  by_cases lt : d<644385
  · exact primeComp80356 pr mod lo lt
  · exact primeComp80548 pr mod (by omega) hi
private theorem part80932to81316 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 647457≤d) (hi : d<650529) : ExcludesThrough 8192 d := by
  by_cases lt : d<648993
  · exact primeComp80932 pr mod lo lt
  · exact primeComp81124 pr mod (by omega) hi
private theorem part80740to81316 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 645921≤d) (hi : d<650529) : ExcludesThrough 8192 d := by
  by_cases lt : d<647457
  · exact primeComp80740 pr mod lo lt
  · exact part80932to81316 pr mod (by omega) hi
private theorem part80356to81316 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 642849≤d) (hi : d<650529) : ExcludesThrough 8192 d := by
  by_cases lt : d<645921
  · exact part80356to80740 pr mod lo lt
  · exact part80740to81316 pr mod (by omega) hi
private theorem part79588to81316 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 636705≤d) (hi : d<650529) : ExcludesThrough 8192 d := by
  by_cases lt : d<642849
  · exact part79588to80356 pr mod lo lt
  · exact part80356to81316 pr mod (by omega) hi
private theorem part78052to81316 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 624417≤d) (hi : d<650529) : ExcludesThrough 8192 d := by
  by_cases lt : d<636705
  · exact part78052to79588 pr mod lo lt
  · exact part79588to81316 pr mod (by omega) hi
private theorem part74980to81316 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 599841≤d) (hi : d<650529) : ExcludesThrough 8192 d := by
  by_cases lt : d<624417
  · exact part74980to78052 pr mod lo lt
  · exact part78052to81316 pr mod (by omega) hi
private theorem part81316to81700 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 650529≤d) (hi : d<653601) : ExcludesThrough 8192 d := by
  by_cases lt : d<652065
  · exact primeComp81316 pr mod lo lt
  · exact primeComp81508 pr mod (by omega) hi
private theorem part81700to82084 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 653601≤d) (hi : d<656673) : ExcludesThrough 8192 d := by
  by_cases lt : d<655137
  · exact primeComp81700 pr mod lo lt
  · exact primeComp81892 pr mod (by omega) hi
private theorem part81316to82084 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 650529≤d) (hi : d<656673) : ExcludesThrough 8192 d := by
  by_cases lt : d<653601
  · exact part81316to81700 pr mod lo lt
  · exact part81700to82084 pr mod (by omega) hi
private theorem part82084to82468 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 656673≤d) (hi : d<659745) : ExcludesThrough 8192 d := by
  by_cases lt : d<658209
  · exact primeComp82084 pr mod lo lt
  · exact primeComp82276 pr mod (by omega) hi
private theorem part82468to82852 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 659745≤d) (hi : d<662817) : ExcludesThrough 8192 d := by
  by_cases lt : d<661281
  · exact primeComp82468 pr mod lo lt
  · exact primeComp82660 pr mod (by omega) hi
private theorem part82084to82852 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 656673≤d) (hi : d<662817) : ExcludesThrough 8192 d := by
  by_cases lt : d<659745
  · exact part82084to82468 pr mod lo lt
  · exact part82468to82852 pr mod (by omega) hi
private theorem part81316to82852 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 650529≤d) (hi : d<662817) : ExcludesThrough 8192 d := by
  by_cases lt : d<656673
  · exact part81316to82084 pr mod lo lt
  · exact part82084to82852 pr mod (by omega) hi
private theorem part82852to83236 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 662817≤d) (hi : d<665889) : ExcludesThrough 8192 d := by
  by_cases lt : d<664353
  · exact primeComp82852 pr mod lo lt
  · exact primeComp83044 pr mod (by omega) hi
private theorem part83236to83620 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 665889≤d) (hi : d<668961) : ExcludesThrough 8192 d := by
  by_cases lt : d<667425
  · exact primeComp83236 pr mod lo lt
  · exact primeComp83428 pr mod (by omega) hi
private theorem part82852to83620 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 662817≤d) (hi : d<668961) : ExcludesThrough 8192 d := by
  by_cases lt : d<665889
  · exact part82852to83236 pr mod lo lt
  · exact part83236to83620 pr mod (by omega) hi
private theorem part83620to84004 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 668961≤d) (hi : d<672033) : ExcludesThrough 8192 d := by
  by_cases lt : d<670497
  · exact primeComp83620 pr mod lo lt
  · exact primeComp83812 pr mod (by omega) hi
private theorem part84004to84388 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 672033≤d) (hi : d<675105) : ExcludesThrough 8192 d := by
  by_cases lt : d<673569
  · exact primeComp84004 pr mod lo lt
  · exact primeComp84196 pr mod (by omega) hi
private theorem part83620to84388 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 668961≤d) (hi : d<675105) : ExcludesThrough 8192 d := by
  by_cases lt : d<672033
  · exact part83620to84004 pr mod lo lt
  · exact part84004to84388 pr mod (by omega) hi
private theorem part82852to84388 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 662817≤d) (hi : d<675105) : ExcludesThrough 8192 d := by
  by_cases lt : d<668961
  · exact part82852to83620 pr mod lo lt
  · exact part83620to84388 pr mod (by omega) hi
private theorem part81316to84388 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 650529≤d) (hi : d<675105) : ExcludesThrough 8192 d := by
  by_cases lt : d<662817
  · exact part81316to82852 pr mod lo lt
  · exact part82852to84388 pr mod (by omega) hi
private theorem part84388to84772 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 675105≤d) (hi : d<678177) : ExcludesThrough 8192 d := by
  by_cases lt : d<676641
  · exact primeComp84388 pr mod lo lt
  · exact primeComp84580 pr mod (by omega) hi
private theorem part84772to85156 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 678177≤d) (hi : d<681249) : ExcludesThrough 8192 d := by
  by_cases lt : d<679713
  · exact primeComp84772 pr mod lo lt
  · exact primeComp84964 pr mod (by omega) hi
private theorem part84388to85156 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 675105≤d) (hi : d<681249) : ExcludesThrough 8192 d := by
  by_cases lt : d<678177
  · exact part84388to84772 pr mod lo lt
  · exact part84772to85156 pr mod (by omega) hi
private theorem part85156to85540 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 681249≤d) (hi : d<684321) : ExcludesThrough 8192 d := by
  by_cases lt : d<682785
  · exact primeComp85156 pr mod lo lt
  · exact primeComp85348 pr mod (by omega) hi
private theorem part85540to85924 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 684321≤d) (hi : d<687393) : ExcludesThrough 8192 d := by
  by_cases lt : d<685857
  · exact primeComp85540 pr mod lo lt
  · exact primeComp85732 pr mod (by omega) hi
private theorem part85156to85924 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 681249≤d) (hi : d<687393) : ExcludesThrough 8192 d := by
  by_cases lt : d<684321
  · exact part85156to85540 pr mod lo lt
  · exact part85540to85924 pr mod (by omega) hi
private theorem part84388to85924 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 675105≤d) (hi : d<687393) : ExcludesThrough 8192 d := by
  by_cases lt : d<681249
  · exact part84388to85156 pr mod lo lt
  · exact part85156to85924 pr mod (by omega) hi
private theorem part85924to86308 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 687393≤d) (hi : d<690465) : ExcludesThrough 8192 d := by
  by_cases lt : d<688929
  · exact primeComp85924 pr mod lo lt
  · exact primeComp86116 pr mod (by omega) hi
private theorem part86308to86692 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 690465≤d) (hi : d<693537) : ExcludesThrough 8192 d := by
  by_cases lt : d<692001
  · exact primeComp86308 pr mod lo lt
  · exact primeComp86500 pr mod (by omega) hi
private theorem part85924to86692 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 687393≤d) (hi : d<693537) : ExcludesThrough 8192 d := by
  by_cases lt : d<690465
  · exact part85924to86308 pr mod lo lt
  · exact part86308to86692 pr mod (by omega) hi
private theorem part86692to87076 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 693537≤d) (hi : d<696609) : ExcludesThrough 8192 d := by
  by_cases lt : d<695073
  · exact primeComp86692 pr mod lo lt
  · exact primeComp86884 pr mod (by omega) hi
private theorem part87268to87500 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 698145≤d) (hi : d<700001) : ExcludesThrough 8192 d := by
  by_cases lt : d<699681
  · exact primeComp87268 pr mod lo lt
  · exact primeComp87460 pr mod (by omega) hi
private theorem part87076to87500 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 696609≤d) (hi : d<700001) : ExcludesThrough 8192 d := by
  by_cases lt : d<698145
  · exact primeComp87076 pr mod lo lt
  · exact part87268to87500 pr mod (by omega) hi
private theorem part86692to87500 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 693537≤d) (hi : d<700001) : ExcludesThrough 8192 d := by
  by_cases lt : d<696609
  · exact part86692to87076 pr mod lo lt
  · exact part87076to87500 pr mod (by omega) hi
private theorem part85924to87500 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 687393≤d) (hi : d<700001) : ExcludesThrough 8192 d := by
  by_cases lt : d<693537
  · exact part85924to86692 pr mod lo lt
  · exact part86692to87500 pr mod (by omega) hi
private theorem part84388to87500 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 675105≤d) (hi : d<700001) : ExcludesThrough 8192 d := by
  by_cases lt : d<687393
  · exact part84388to85924 pr mod lo lt
  · exact part85924to87500 pr mod (by omega) hi
private theorem part81316to87500 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 650529≤d) (hi : d<700001) : ExcludesThrough 8192 d := by
  by_cases lt : d<675105
  · exact part81316to84388 pr mod lo lt
  · exact part84388to87500 pr mod (by omega) hi
private theorem part74980to87500 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 599841≤d) (hi : d<700001) : ExcludesThrough 8192 d := by
  by_cases lt : d<650529
  · exact part74980to81316 pr mod lo lt
  · exact part81316to87500 pr mod (by omega) hi
theorem factors500001to700001 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 500001≤d) (hi : d<700001) : ExcludesThrough 8192 d := by
  by_cases lt : d<599841
  · exact part62500to74980 pr mod lo lt
  · exact part74980to87500 pr mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
