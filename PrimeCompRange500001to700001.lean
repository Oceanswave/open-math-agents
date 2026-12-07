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
theorem factors500001to700001 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 500001≤d) (hi : d<700001) : ExcludesThrough 8192 d := by
  by_cases h62500 : d<501537
  · exact primeComp62500 pr mod (by omega) h62500
  by_cases h62692 : d<503073
  · exact primeComp62692 pr mod (by omega) h62692
  by_cases h62884 : d<504609
  · exact primeComp62884 pr mod (by omega) h62884
  by_cases h63076 : d<506145
  · exact primeComp63076 pr mod (by omega) h63076
  by_cases h63268 : d<507681
  · exact primeComp63268 pr mod (by omega) h63268
  by_cases h63460 : d<509217
  · exact primeComp63460 pr mod (by omega) h63460
  by_cases h63652 : d<510753
  · exact primeComp63652 pr mod (by omega) h63652
  by_cases h63844 : d<512289
  · exact primeComp63844 pr mod (by omega) h63844
  by_cases h64036 : d<513825
  · exact primeComp64036 pr mod (by omega) h64036
  by_cases h64228 : d<515361
  · exact primeComp64228 pr mod (by omega) h64228
  by_cases h64420 : d<516897
  · exact primeComp64420 pr mod (by omega) h64420
  by_cases h64612 : d<518433
  · exact primeComp64612 pr mod (by omega) h64612
  by_cases h64804 : d<519969
  · exact primeComp64804 pr mod (by omega) h64804
  by_cases h64996 : d<521505
  · exact primeComp64996 pr mod (by omega) h64996
  by_cases h65188 : d<523041
  · exact primeComp65188 pr mod (by omega) h65188
  by_cases h65380 : d<524577
  · exact primeComp65380 pr mod (by omega) h65380
  by_cases h65572 : d<526113
  · exact primeComp65572 pr mod (by omega) h65572
  by_cases h65764 : d<527649
  · exact primeComp65764 pr mod (by omega) h65764
  by_cases h65956 : d<529185
  · exact primeComp65956 pr mod (by omega) h65956
  by_cases h66148 : d<530721
  · exact primeComp66148 pr mod (by omega) h66148
  by_cases h66340 : d<532257
  · exact primeComp66340 pr mod (by omega) h66340
  by_cases h66532 : d<533793
  · exact primeComp66532 pr mod (by omega) h66532
  by_cases h66724 : d<535329
  · exact primeComp66724 pr mod (by omega) h66724
  by_cases h66916 : d<536865
  · exact primeComp66916 pr mod (by omega) h66916
  by_cases h67108 : d<538401
  · exact primeComp67108 pr mod (by omega) h67108
  by_cases h67300 : d<539937
  · exact primeComp67300 pr mod (by omega) h67300
  by_cases h67492 : d<541473
  · exact primeComp67492 pr mod (by omega) h67492
  by_cases h67684 : d<543009
  · exact primeComp67684 pr mod (by omega) h67684
  by_cases h67876 : d<544545
  · exact primeComp67876 pr mod (by omega) h67876
  by_cases h68068 : d<546081
  · exact primeComp68068 pr mod (by omega) h68068
  by_cases h68260 : d<547617
  · exact primeComp68260 pr mod (by omega) h68260
  by_cases h68452 : d<549153
  · exact primeComp68452 pr mod (by omega) h68452
  by_cases h68644 : d<550689
  · exact primeComp68644 pr mod (by omega) h68644
  by_cases h68836 : d<552225
  · exact primeComp68836 pr mod (by omega) h68836
  by_cases h69028 : d<553761
  · exact primeComp69028 pr mod (by omega) h69028
  by_cases h69220 : d<555297
  · exact primeComp69220 pr mod (by omega) h69220
  by_cases h69412 : d<556833
  · exact primeComp69412 pr mod (by omega) h69412
  by_cases h69604 : d<558369
  · exact primeComp69604 pr mod (by omega) h69604
  by_cases h69796 : d<559905
  · exact primeComp69796 pr mod (by omega) h69796
  by_cases h69988 : d<561441
  · exact primeComp69988 pr mod (by omega) h69988
  by_cases h70180 : d<562977
  · exact primeComp70180 pr mod (by omega) h70180
  by_cases h70372 : d<564513
  · exact primeComp70372 pr mod (by omega) h70372
  by_cases h70564 : d<566049
  · exact primeComp70564 pr mod (by omega) h70564
  by_cases h70756 : d<567585
  · exact primeComp70756 pr mod (by omega) h70756
  by_cases h70948 : d<569121
  · exact primeComp70948 pr mod (by omega) h70948
  by_cases h71140 : d<570657
  · exact primeComp71140 pr mod (by omega) h71140
  by_cases h71332 : d<572193
  · exact primeComp71332 pr mod (by omega) h71332
  by_cases h71524 : d<573729
  · exact primeComp71524 pr mod (by omega) h71524
  by_cases h71716 : d<575265
  · exact primeComp71716 pr mod (by omega) h71716
  by_cases h71908 : d<576801
  · exact primeComp71908 pr mod (by omega) h71908
  by_cases h72100 : d<578337
  · exact primeComp72100 pr mod (by omega) h72100
  by_cases h72292 : d<579873
  · exact primeComp72292 pr mod (by omega) h72292
  by_cases h72484 : d<581409
  · exact primeComp72484 pr mod (by omega) h72484
  by_cases h72676 : d<582945
  · exact primeComp72676 pr mod (by omega) h72676
  by_cases h72868 : d<584481
  · exact primeComp72868 pr mod (by omega) h72868
  by_cases h73060 : d<586017
  · exact primeComp73060 pr mod (by omega) h73060
  by_cases h73252 : d<587553
  · exact primeComp73252 pr mod (by omega) h73252
  by_cases h73444 : d<589089
  · exact primeComp73444 pr mod (by omega) h73444
  by_cases h73636 : d<590625
  · exact primeComp73636 pr mod (by omega) h73636
  by_cases h73828 : d<592161
  · exact primeComp73828 pr mod (by omega) h73828
  by_cases h74020 : d<593697
  · exact primeComp74020 pr mod (by omega) h74020
  by_cases h74212 : d<595233
  · exact primeComp74212 pr mod (by omega) h74212
  by_cases h74404 : d<596769
  · exact primeComp74404 pr mod (by omega) h74404
  by_cases h74596 : d<598305
  · exact primeComp74596 pr mod (by omega) h74596
  by_cases h74788 : d<599841
  · exact primeComp74788 pr mod (by omega) h74788
  by_cases h74980 : d<601377
  · exact primeComp74980 pr mod (by omega) h74980
  by_cases h75172 : d<602913
  · exact primeComp75172 pr mod (by omega) h75172
  by_cases h75364 : d<604449
  · exact primeComp75364 pr mod (by omega) h75364
  by_cases h75556 : d<605985
  · exact primeComp75556 pr mod (by omega) h75556
  by_cases h75748 : d<607521
  · exact primeComp75748 pr mod (by omega) h75748
  by_cases h75940 : d<609057
  · exact primeComp75940 pr mod (by omega) h75940
  by_cases h76132 : d<610593
  · exact primeComp76132 pr mod (by omega) h76132
  by_cases h76324 : d<612129
  · exact primeComp76324 pr mod (by omega) h76324
  by_cases h76516 : d<613665
  · exact primeComp76516 pr mod (by omega) h76516
  by_cases h76708 : d<615201
  · exact primeComp76708 pr mod (by omega) h76708
  by_cases h76900 : d<616737
  · exact primeComp76900 pr mod (by omega) h76900
  by_cases h77092 : d<618273
  · exact primeComp77092 pr mod (by omega) h77092
  by_cases h77284 : d<619809
  · exact primeComp77284 pr mod (by omega) h77284
  by_cases h77476 : d<621345
  · exact primeComp77476 pr mod (by omega) h77476
  by_cases h77668 : d<622881
  · exact primeComp77668 pr mod (by omega) h77668
  by_cases h77860 : d<624417
  · exact primeComp77860 pr mod (by omega) h77860
  by_cases h78052 : d<625953
  · exact primeComp78052 pr mod (by omega) h78052
  by_cases h78244 : d<627489
  · exact primeComp78244 pr mod (by omega) h78244
  by_cases h78436 : d<629025
  · exact primeComp78436 pr mod (by omega) h78436
  by_cases h78628 : d<630561
  · exact primeComp78628 pr mod (by omega) h78628
  by_cases h78820 : d<632097
  · exact primeComp78820 pr mod (by omega) h78820
  by_cases h79012 : d<633633
  · exact primeComp79012 pr mod (by omega) h79012
  by_cases h79204 : d<635169
  · exact primeComp79204 pr mod (by omega) h79204
  by_cases h79396 : d<636705
  · exact primeComp79396 pr mod (by omega) h79396
  by_cases h79588 : d<638241
  · exact primeComp79588 pr mod (by omega) h79588
  by_cases h79780 : d<639777
  · exact primeComp79780 pr mod (by omega) h79780
  by_cases h79972 : d<641313
  · exact primeComp79972 pr mod (by omega) h79972
  by_cases h80164 : d<642849
  · exact primeComp80164 pr mod (by omega) h80164
  by_cases h80356 : d<644385
  · exact primeComp80356 pr mod (by omega) h80356
  by_cases h80548 : d<645921
  · exact primeComp80548 pr mod (by omega) h80548
  by_cases h80740 : d<647457
  · exact primeComp80740 pr mod (by omega) h80740
  by_cases h80932 : d<648993
  · exact primeComp80932 pr mod (by omega) h80932
  by_cases h81124 : d<650529
  · exact primeComp81124 pr mod (by omega) h81124
  by_cases h81316 : d<652065
  · exact primeComp81316 pr mod (by omega) h81316
  by_cases h81508 : d<653601
  · exact primeComp81508 pr mod (by omega) h81508
  by_cases h81700 : d<655137
  · exact primeComp81700 pr mod (by omega) h81700
  by_cases h81892 : d<656673
  · exact primeComp81892 pr mod (by omega) h81892
  by_cases h82084 : d<658209
  · exact primeComp82084 pr mod (by omega) h82084
  by_cases h82276 : d<659745
  · exact primeComp82276 pr mod (by omega) h82276
  by_cases h82468 : d<661281
  · exact primeComp82468 pr mod (by omega) h82468
  by_cases h82660 : d<662817
  · exact primeComp82660 pr mod (by omega) h82660
  by_cases h82852 : d<664353
  · exact primeComp82852 pr mod (by omega) h82852
  by_cases h83044 : d<665889
  · exact primeComp83044 pr mod (by omega) h83044
  by_cases h83236 : d<667425
  · exact primeComp83236 pr mod (by omega) h83236
  by_cases h83428 : d<668961
  · exact primeComp83428 pr mod (by omega) h83428
  by_cases h83620 : d<670497
  · exact primeComp83620 pr mod (by omega) h83620
  by_cases h83812 : d<672033
  · exact primeComp83812 pr mod (by omega) h83812
  by_cases h84004 : d<673569
  · exact primeComp84004 pr mod (by omega) h84004
  by_cases h84196 : d<675105
  · exact primeComp84196 pr mod (by omega) h84196
  by_cases h84388 : d<676641
  · exact primeComp84388 pr mod (by omega) h84388
  by_cases h84580 : d<678177
  · exact primeComp84580 pr mod (by omega) h84580
  by_cases h84772 : d<679713
  · exact primeComp84772 pr mod (by omega) h84772
  by_cases h84964 : d<681249
  · exact primeComp84964 pr mod (by omega) h84964
  by_cases h85156 : d<682785
  · exact primeComp85156 pr mod (by omega) h85156
  by_cases h85348 : d<684321
  · exact primeComp85348 pr mod (by omega) h85348
  by_cases h85540 : d<685857
  · exact primeComp85540 pr mod (by omega) h85540
  by_cases h85732 : d<687393
  · exact primeComp85732 pr mod (by omega) h85732
  by_cases h85924 : d<688929
  · exact primeComp85924 pr mod (by omega) h85924
  by_cases h86116 : d<690465
  · exact primeComp86116 pr mod (by omega) h86116
  by_cases h86308 : d<692001
  · exact primeComp86308 pr mod (by omega) h86308
  by_cases h86500 : d<693537
  · exact primeComp86500 pr mod (by omega) h86500
  by_cases h86692 : d<695073
  · exact primeComp86692 pr mod (by omega) h86692
  by_cases h86884 : d<696609
  · exact primeComp86884 pr mod (by omega) h86884
  by_cases h87076 : d<698145
  · exact primeComp87076 pr mod (by omega) h87076
  by_cases h87268 : d<699681
  · exact primeComp87268 pr mod (by omega) h87268
  exact primeComp87460 pr mod (by omega) (by omega)
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
