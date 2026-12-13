module

public import Spread.CheckEnt0

/-! The order-five moment bound for Shannon entropy. Block 2 of 2. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Five
open F8
set_option maxRecDepth 80000
set_option maxHeartbeats 40000000
set_option Elab.async false

namespace EG1

def polys (n : ℕ) : Pent :=
  if n < 33 then
    if n < 16 then
      if n < 8 then
        if n < 4 then
          if n < 2 then
            if n < 1 then ⟨e0,e0,e0,e1,e1⟩ else ⟨e0,e0,e3,e4,e7⟩
            else if n < 3 then ⟨e0,e0,e5,e3,e6⟩ else ⟨e0,e0,e7,e2,e5⟩
          else if n < 6 then
            if n < 5 then ⟨e0,e1,e1,e0,e0⟩ else ⟨e0,e1,e2,e5,e6⟩
            else if n < 7 then ⟨e0,e1,e4,e2,e7⟩ else ⟨e0,e1,e6,e3,e4⟩
        else if n < 12 then
          if n < 10 then
            if n < 9 then ⟨e0,e2,e2,e3,e3⟩ else ⟨e0,e2,e5,e0,e7⟩
            else if n < 11 then ⟨e0,e2,e7,e1,e4⟩ else ⟨e0,e3,e3,e2,e2⟩
          else if n < 14 then
            if n < 13 then ⟨e0,e3,e4,e1,e6⟩ else ⟨e0,e3,e6,e0,e5⟩
            else if n < 15 then ⟨e0,e4,e4,e5,e5⟩ else ⟨e0,e4,e7,e0,e3⟩
      else if n < 24 then
        if n < 20 then
          if n < 18 then
            if n < 17 then ⟨e0,e5,e5,e4,e4⟩ else ⟨e0,e5,e6,e1,e2⟩
            else if n < 19 then ⟨e0,e6,e6,e7,e7⟩ else ⟨e0,e7,e7,e6,e6⟩
          else if n < 22 then
            if n < 21 then ⟨e1,e1,e1,e0,e1⟩ else ⟨e1,e1,e2,e0,e2⟩
            else if n < 23 then ⟨e1,e1,e3,e0,e3⟩ else ⟨e1,e1,e4,e0,e4⟩
        else if n < 28 then
          if n < 26 then
            if n < 25 then ⟨e1,e1,e5,e0,e5⟩ else ⟨e1,e1,e6,e0,e6⟩
            else if n < 27 then ⟨e1,e1,e7,e0,e7⟩ else ⟨e1,e2,e3,e4,e4⟩
          else if n < 30 then
            if n < 29 then ⟨e1,e2,e5,e1,e7⟩ else ⟨e1,e3,e3,e6,e7⟩
            else if n < 31 then
              ⟨e1,e3,e6,e1,e5⟩
              else if n < 32 then ⟨e1,e4,e5,e6,e6⟩ else ⟨e1,e4,e7,e1,e3⟩
    else if n < 50 then
      if n < 41 then
        if n < 37 then
          if n < 35 then
            if n < 34 then ⟨e1,e5,e5,e2,e3⟩ else ⟨e1,e6,e7,e2,e2⟩
            else if n < 36 then ⟨e1,e7,e7,e4,e5⟩ else ⟨e2,e2,e2,e4,e6⟩
          else if n < 39 then
            if n < 38 then ⟨e2,e2,e4,e1,e5⟩ else ⟨e2,e2,e5,e2,e7⟩
            else if n < 40 then ⟨e2,e3,e5,e3,e7⟩ else ⟨e2,e3,e6,e2,e5⟩
        else if n < 45 then
          if n < 43 then
            if n < 42 then ⟨e2,e3,e7,e0,e6⟩ else ⟨e2,e4,e5,e4,e7⟩
            else if n < 44 then ⟨e2,e4,e6,e0,e0⟩ else ⟨e2,e4,e7,e2,e3⟩
          else if n < 47 then
            if n < 46 then ⟨e2,e5,e5,e5,e7⟩ else ⟨e2,e5,e6,e6,e7⟩
            else if n < 48 then
              ⟨e2,e5,e7,e7,e7⟩
              else if n < 49 then ⟨e2,e6,e6,e1,e3⟩ else ⟨e3,e3,e5,e1,e4⟩
      else if n < 58 then
        if n < 54 then
          if n < 52 then
            if n < 51 then ⟨e3,e3,e6,e3,e5⟩ else ⟨e3,e4,e5,e0,e2⟩
            else if n < 53 then ⟨e3,e4,e6,e4,e5⟩ else ⟨e3,e4,e7,e3,e3⟩
          else if n < 56 then
            if n < 55 then ⟨e3,e5,e6,e5,e5⟩ else ⟨e3,e6,e6,e5,e6⟩
            else if n < 57 then ⟨e3,e6,e7,e5,e7⟩ else ⟨e3,e7,e7,e1,e2⟩
        else if n < 62 then
          if n < 60 then
            if n < 59 then ⟨e4,e4,e4,e2,e6⟩ else ⟨e4,e4,e6,e1,e7⟩
            else if n < 61 then ⟨e4,e4,e7,e3,e4⟩ else ⟨e4,e5,e7,e3,e5⟩
          else if n < 64 then
            if n < 63 then ⟨e4,e6,e7,e3,e6⟩ else ⟨e4,e7,e7,e3,e7⟩
            else if n < 65 then
              ⟨e5,e5,e7,e1,e6⟩
              else if n < 66 then ⟨e5,e6,e7,e0,e4⟩ else ⟨e6,e6,e6,e2,e4⟩

def w0 (n : ℕ) : ℤ :=
  if n < 33 then
    if n < 16 then
      if n < 8 then
        if n < 4 then
          if n < 2 then
            if n < 1 then 0 else 8869
            else if n < 3 then (-7920) else (-949)
          else if n < 6 then
            if n < 5 then 0 else (-7960)
            else if n < 7 then 8753 else (-793)
        else if n < 12 then
          if n < 10 then
            if n < 9 then (-7026) else 3796
            else if n < 11 then 7490 else 5200
          else if n < 14 then
            if n < 13 then (-1133) else (-217)
            else if n < 15 then (-5208) else (-3579)
      else if n < 24 then
        if n < 20 then
          if n < 18 then
            if n < 17 then (-9033) else (-6356)
            else if n < 19 then 12234 else 3832
          else if n < 22 then
            if n < 21 then 0 else 2818
            else if n < 23 then 755 else 8457
        else if n < 28 then
          if n < 26 then
            if n < 25 then 3758 else (-11275)
            else if n < 27 then (-4513) else 3818
          else if n < 30 then
            if n < 29 then 1831 else (-14391)
            else if n < 31 then
              (-18814)
              else if n < 32 then (-802) else 16983
    else if n < 50 then
      if n < 41 then
        if n < 37 then
          if n < 35 then
            if n < 34 then 12540 else (-3016)
            else if n < 36 then 1851 else 389
          else if n < 39 then
            if n < 38 then (-2883) else (-2777)
            else if n < 40 then (-3234) else 7064
        else if n < 45 then
          if n < 43 then
            if n < 42 then 14092 else (-12257)
            else if n < 44 then 0 else (-7667)
          else if n < 47 then
            if n < 46 then 16388 else 11614
            else if n < 48 then
              (-14482)
              else if n < 49 then 862 else (-13724)
      else if n < 58 then
        if n < 54 then
          if n < 52 then
            if n < 51 then (-5640) else 15908
            else if n < 53 then (-3947) else 10116
          else if n < 56 then
            if n < 55 then 4365 else 9613
            else if n < 57 then (-827) else 10447
        else if n < 62 then
          if n < 60 then
            if n < 59 then (-2002) else 2021
            else if n < 61 then (-6836) else 4061
          else if n < 64 then
            if n < 63 then 5193 else (-10749)
            else if n < 65 then
              3277
              else if n < 66 then (-30000) else 1614

def w1 (n : ℕ) : ℤ :=
  if n < 33 then
    if n < 16 then
      if n < 8 then
        if n < 4 then
          if n < 2 then
            if n < 1 then 354 else 843
            else if n < 3 then 1184 else 381
          else if n < 6 then
            if n < 5 then (-915) else (-2144)
            else if n < 7 then (-1140) else (-4701)
        else if n < 12 then
          if n < 10 then
            if n < 9 then 188 else 234
            else if n < 11 then (-3198) else 1741
          else if n < 14 then
            if n < 13 then 1987 else (-2574)
            else if n < 15 then (-1731) else 406
      else if n < 24 then
        if n < 20 then
          if n < 18 then
            if n < 17 then (-1050) else (-1411)
            else if n < 19 then 607 else (-955)
          else if n < 22 then
            if n < 21 then 831 else (-888)
            else if n < 23 then (-1096) else 1868
        else if n < 28 then
          if n < 26 then
            if n < 25 then (-275) else (-2554)
            else if n < 27 then 2377 else (-1272)
          else if n < 30 then
            if n < 29 then 318 else (-1971)
            else if n < 31 then
              (-3147)
              else if n < 32 then (-920) else 3484
    else if n < 50 then
      if n < 41 then
        if n < 37 then
          if n < 35 then
            if n < 34 then (-381) else 1203
            else if n < 36 then 4219 else (-192)
          else if n < 39 then
            if n < 38 then 627 else 899
            else if n < 40 then 880 else 3674
        else if n < 45 then
          if n < 43 then
            if n < 42 then (-5400) else (-32)
            else if n < 44 then 802 else (-3772)
          else if n < 47 then
            if n < 46 then 1413 else 2456
            else if n < 48 then
              (-4208)
              else if n < 49 then 1000 else (-1807)
      else if n < 58 then
        if n < 54 then
          if n < 52 then
            if n < 51 then (-750) else 2693
            else if n < 53 then (-404) else 1864
          else if n < 56 then
            if n < 55 then (-96) else 2642
            else if n < 57 then (-205) else 1188
        else if n < 62 then
          if n < 60 then
            if n < 59 then (-2395) else (-1065)
            else if n < 61 then (-1752) else 1009
          else if n < 64 then
            if n < 63 then (-2047) else 341
            else if n < 65 then
              (-2583)
              else if n < 66 then (-3521) else 1223

def w2 (n : ℕ) : ℤ :=
  if n < 33 then
    if n < 16 then
      if n < 8 then
        if n < 4 then
          if n < 2 then
            if n < 1 then 0 else (-270)
            else if n < 3 then (-349) else 619
          else if n < 6 then
            if n < 5 then 0 else 1900
            else if n < 7 then (-1108) else (-792)
        else if n < 12 then
          if n < 10 then
            if n < 9 then (-310) else (-625)
            else if n < 11 then 164 else (-173)
          else if n < 14 then
            if n < 13 then (-927) else 988
            else if n < 15 then 478 else (-363)
      else if n < 24 then
        if n < 20 then
          if n < 18 then
            if n < 17 then 371 else 763
            else if n < 19 then (-168) else (-199)
          else if n < 22 then
            if n < 21 then 0 else 499
            else if n < 23 then 618 else (-832)
        else if n < 28 then
          if n < 26 then
            if n < 25 then 166 else 333
            else if n < 27 then (-783) else 636
          else if n < 30 then
            if n < 29 then 650 else 976
            else if n < 31 then
              272
              else if n < 32 then (-693) else (-922)
    else if n < 50 then
      if n < 41 then
        if n < 37 then
          if n < 35 then
            if n < 34 then 460 else 56
            else if n < 36 then (-1436) else 278
          else if n < 39 then
            if n < 38 then (-107) else (-1297)
            else if n < 40 then 364 else (-1129)
        else if n < 45 then
          if n < 43 then
            if n < 42 then 1136 else 1495
            else if n < 44 then 0 else 95
          else if n < 47 then
            if n < 46 then (-379) else 616
            else if n < 48 then
              610
              else if n < 49 then (-325) else (-182)
      else if n < 58 then
        if n < 54 then
          if n < 52 then
            if n < 51 then 72 else (-1286)
            else if n < 53 then (-711) else 5
          else if n < 56 then
            if n < 55 then (-615) else 1027
            else if n < 57 then (-170) else 180
        else if n < 62 then
          if n < 60 then
            if n < 59 then (-161) else 432
            else if n < 61 then 270 else (-195)
          else if n < 64 then
            if n < 63 then (-366) else 306
            else if n < 65 then
              2
              else if n < 66 then 150 else (-117)

def w3 (n : ℕ) : ℤ :=
  if n < 33 then
    if n < 16 then
      if n < 8 then
        if n < 4 then
          if n < 2 then
            if n < 1 then 572 else 639
            else if n < 3 then 640 else 348
          else if n < 6 then
            if n < 5 then (-102) else (-1900)
            else if n < 7 then (-863) else (-1249)
        else if n < 12 then
          if n < 10 then
            if n < 9 then 102 else (-404)
            else if n < 11 then 778 else (-43)
          else if n < 14 then
            if n < 13 then 1046 else (-837)
            else if n < 15 then (-233) else (-490)
      else if n < 24 then
        if n < 20 then
          if n < 18 then
            if n < 17 then (-73) else 706
            else if n < 19 then (-46) else (-101)
          else if n < 22 then
            if n < 21 then 15 else (-269)
            else if n < 23 then (-203) else 230
        else if n < 28 then
          if n < 26 then
            if n < 25 then (-72) else (-101)
            else if n < 27 then 203 else 366
          else if n < 30 then
            if n < 29 then (-662) else 321
            else if n < 31 then
              (-320)
              else if n < 32 then 629 else 34
    else if n < 50 then
      if n < 41 then
        if n < 37 then
          if n < 35 then
            if n < 34 then 354 else 376
            else if n < 36 then 1010 else 191
          else if n < 39 then
            if n < 38 then 115 else 506
            else if n < 40 then 572 else 220
        else if n < 45 then
          if n < 43 then
            if n < 42 then (-1042) else (-192)
            else if n < 44 then 843 else 137
          else if n < 47 then
            if n < 46 then 221 else (-189)
            else if n < 48 then
              (-266)
              else if n < 49 then 158 else 78
      else if n < 58 then
        if n < 54 then
          if n < 52 then
            if n < 51 then 155 else (-113)
            else if n < 53 then (-65) else (-143)
          else if n < 56 then
            if n < 55 then 272 else (-310)
            else if n < 57 then 725 else (-180)
        else if n < 62 then
          if n < 60 then
            if n < 59 then 194 else (-55)
            else if n < 61 then (-298) else 793
          else if n < 64 then
            if n < 63 then 163 else 228
            else if n < 65 then
              (-295)
              else if n < 66 then (-419) else 108

def w4 (n : ℕ) : ℤ :=
  if n < 33 then
    if n < 16 then
      if n < 8 then
        if n < 4 then
          if n < 2 then
            if n < 1 then 1738 else 5580
            else if n < 3 then (-7244) else 6000
          else if n < 6 then
            if n < 5 then 151 else 14082
            else if n < 7 then (-2548) else (-21602)
        else if n < 12 then
          if n < 10 then
            if n < 9 then (-11697) else 4427
            else if n < 11 then 16134 else (-2434)
          else if n < 14 then
            if n < 13 then (-1875) else 4662
            else if n < 15 then 3477 else (-14122)
      else if n < 24 then
        if n < 20 then
          if n < 18 then
            if n < 17 then (-5660) else (-5794)
            else if n < 19 then 7940 else 7462
          else if n < 22 then
            if n < 21 then (-293) else 17013
            else if n < 23 then (-3328) else (-5500)
        else if n < 28 then
          if n < 26 then
            if n < 25 then 10941 else (-11351)
            else if n < 27 then (-8494) else 4869
          else if n < 30 then
            if n < 29 then 22515 else (-10068)
            else if n < 31 then
              (-18169)
              else if n < 32 then 2260 else (-8260)
    else if n < 50 then
      if n < 41 then
        if n < 37 then
          if n < 35 then
            if n < 34 then 26864 else (-2109)
            else if n < 36 then (-12669) else (-4120)
          else if n < 39 then
            if n < 38 then (-6775) else (-16393)
            else if n < 40 then 6379 else (-7070)
        else if n < 45 then
          if n < 43 then
            if n < 42 then 28616 else (-7197)
            else if n < 44 then 2669 else (-6041)
          else if n < 47 then
            if n < 46 then 4128 else (-359)
            else if n < 48 then
              756
              else if n < 49 then 2762 else (-12104)
      else if n < 58 then
        if n < 54 then
          if n < 52 then
            if n < 51 then 6275 else (-2026)
            else if n < 53 then 6633 else 17410
          else if n < 56 then
            if n < 55 then (-17236) else 18519
            else if n < 57 then (-2042) else 4876
        else if n < 62 then
          if n < 60 then
            if n < 59 then 2129 else 4387
            else if n < 61 then (-3948) else 1920
          else if n < 64 then
            if n < 63 then 14406 else (-8111)
            else if n < 65 then
              7541
              else if n < 66 then (-30000) else 4053

def w5 (n : ℕ) : ℤ :=
  if n < 33 then
    if n < 16 then
      if n < 8 then
        if n < 4 then
          if n < 2 then
            if n < 1 then (-226) else 1058
            else if n < 3 then 1058 else 1058
          else if n < 6 then
            if n < 5 then (-220) else (-269)
            else if n < 7 then (-269) else (-269)
        else if n < 12 then
          if n < 10 then
            if n < 9 then (-391) else (-150)
            else if n < 11 then (-1368) else 729
          else if n < 14 then
            if n < 13 then (-1368) else (-150)
            else if n < 15 then (-391) else (-150)
      else if n < 24 then
        if n < 20 then
          if n < 18 then
            if n < 17 then 729 else (-1368)
            else if n < 19 then (-391) else 729
          else if n < 22 then
            if n < 21 then 56 else 231
            else if n < 23 then (-142) else 231
        else if n < 28 then
          if n < 26 then
            if n < 25 then (-142) else 231
            else if n < 27 then (-142) else 592
          else if n < 30 then
            if n < 29 then 527 else (-630)
            else if n < 31 then
              527
              else if n < 32 then 592 else 527
    else if n < 50 then
      if n < 41 then
        if n < 37 then
          if n < 35 then
            if n < 34 then (-630) else 592
            else if n < 36 then (-630) else (-500)
          else if n < 39 then
            if n < 38 then 688 else (-924)
            else if n < 40 then (-680) else 1351
        else if n < 45 then
          if n < 43 then
            if n < 42 then (-1155) else 1351
            else if n < 44 then 1900 else 100
          else if n < 47 then
            if n < 46 then 1108 else 100
            else if n < 48 then
              (-779)
              else if n < 49 then 688 else 836
      else if n < 58 then
        if n < 54 then
          if n < 52 then
            if n < 51 then 1108 else (-1155)
            else if n < 53 then 100 else (-779)
          else if n < 56 then
            if n < 55 then (-779) else (-924)
            else if n < 57 then (-680) else 836
        else if n < 62 then
          if n < 60 then
            if n < 59 then (-500) else 688
            else if n < 61 then (-924) else (-680)
          else if n < 64 then
            if n < 63 then 1351 else 1108
            else if n < 65 then
              836
              else if n < 66 then (-1155) else (-500)

def w6 (n : ℕ) : ℤ :=
  if n < 33 then
    if n < 16 then
      if n < 8 then
        if n < 4 then
          if n < 2 then
            if n < 1 then 0 else 2293
            else if n < 3 then (-7878) else 5585
          else if n < 6 then
            if n < 5 then 0 else 11863
            else if n < 7 then 882 else (-12745)
        else if n < 12 then
          if n < 10 then
            if n < 9 then (-11413) else 3786
            else if n < 11 then 11493 else (-3846)
          else if n < 14 then
            if n < 13 then (-6179) else 5841
            else if n < 15 then 5726 else (-9627)
      else if n < 24 then
        if n < 20 then
          if n < 18 then
            if n < 17 then (-4669) else (-5314)
            else if n < 19 then 5687 else 8515
          else if n < 22 then
            if n < 21 then 0 else 15021
            else if n < 23 then (-206) else (-6480)
        else if n < 28 then
          if n < 26 then
            if n < 25 then 7218 else (-8541)
            else if n < 27 then (-7012) else 2478
          else if n < 30 then
            if n < 29 then 21962 else (-6238)
            else if n < 31 then
              (-13513)
              else if n < 32 then (-65) else (-8449)
    else if n < 50 then
      if n < 41 then
        if n < 37 then
          if n < 35 then
            if n < 34 then 21115 else (-2414)
            else if n < 36 then (-14877) else (-4505)
          else if n < 39 then
            if n < 38 then (-4842) else (-13896)
            else if n < 40 then 3248 else (-7425)
        else if n < 45 then
          if n < 43 then
            if n < 42 then 30000 else (-7040)
            else if n < 44 then 0 else (-6422)
          else if n < 47 then
            if n < 46 then 2546 else (-2047)
            else if n < 48 then
              2038
              else if n < 49 then 827 else (-10511)
      else if n < 58 then
        if n < 54 then
          if n < 52 then
            if n < 51 then 8122 else (-8256)
            else if n < 53 then 8469 else 14048
          else if n < 56 then
            if n < 55 then (-16086) else 12606
            else if n < 57 then (-3454) else 90
        else if n < 62 then
          if n < 60 then
            if n < 59 then 2143 else 4015
            else if n < 61 then 1289 else 206
          else if n < 64 then
            if n < 63 then 14466 else (-10668)
            else if n < 65 then
              10421
              else if n < 66 then (-21744) else 2362

def w7 (n : ℕ) : ℤ :=
  if n < 33 then
    if n < 16 then
      if n < 8 then
        if n < 4 then
          if n < 2 then
            if n < 1 then 0 else 0
            else if n < 3 then 1 else 0
          else if n < 6 then
            if n < 5 then 0 else 0
            else if n < 7 then 0 else 0
        else if n < 12 then
          if n < 10 then
            if n < 9 then 0 else 0
            else if n < 11 then 0 else 0
          else if n < 14 then
            if n < 13 then 0 else 0
            else if n < 15 then 0 else 0
      else if n < 24 then
        if n < 20 then
          if n < 18 then
            if n < 17 then 0 else 0
            else if n < 19 then 0 else 0
          else if n < 22 then
            if n < 21 then 0 else 0
            else if n < 23 then 0 else 0
        else if n < 28 then
          if n < 26 then
            if n < 25 then 0 else 0
            else if n < 27 then 0 else 0
          else if n < 30 then
            if n < 29 then 0 else 0
            else if n < 31 then
              0
              else if n < 32 then 0 else 0
    else if n < 50 then
      if n < 41 then
        if n < 37 then
          if n < 35 then
            if n < 34 then 0 else 0
            else if n < 36 then 0 else 0
          else if n < 39 then
            if n < 38 then 0 else 1
            else if n < 40 then 0 else 0
        else if n < 45 then
          if n < 43 then
            if n < 42 then 0 else 0
            else if n < 44 then 0 else 0
          else if n < 47 then
            if n < 46 then 0 else 0
            else if n < 48 then
              0
              else if n < 49 then 0 else 0
      else if n < 58 then
        if n < 54 then
          if n < 52 then
            if n < 51 then 0 else 0
            else if n < 53 then 0 else 0
          else if n < 56 then
            if n < 55 then 0 else 0
            else if n < 57 then 0 else 0
        else if n < 62 then
          if n < 60 then
            if n < 59 then 0 else 0
            else if n < 61 then 0 else 0
          else if n < 64 then
            if n < 63 then 0 else 0
            else if n < 65 then
              0
              else if n < 66 then 0 else 0

def w8 (n : ℕ) : ℤ :=
  if n < 33 then
    if n < 16 then
      if n < 8 then
        if n < 4 then
          if n < 2 then
            if n < 1 then 0 else 0
            else if n < 3 then 0 else 0
          else if n < 6 then
            if n < 5 then 0 else 0
            else if n < 7 then 0 else 0
        else if n < 12 then
          if n < 10 then
            if n < 9 then 0 else 0
            else if n < 11 then 0 else 0
          else if n < 14 then
            if n < 13 then 0 else 0
            else if n < 15 then 0 else 0
      else if n < 24 then
        if n < 20 then
          if n < 18 then
            if n < 17 then 0 else (-1)
            else if n < 19 then 0 else 0
          else if n < 22 then
            if n < 21 then 0 else 1
            else if n < 23 then 0 else 0
        else if n < 28 then
          if n < 26 then
            if n < 25 then 0 else 0
            else if n < 27 then 0 else 0
          else if n < 30 then
            if n < 29 then 0 else 0
            else if n < 31 then
              0
              else if n < 32 then 0 else 0
    else if n < 50 then
      if n < 41 then
        if n < 37 then
          if n < 35 then
            if n < 34 then 0 else 0
            else if n < 36 then 0 else 0
          else if n < 39 then
            if n < 38 then 0 else 0
            else if n < 40 then 0 else 0
        else if n < 45 then
          if n < 43 then
            if n < 42 then 0 else 0
            else if n < 44 then 0 else 0
          else if n < 47 then
            if n < 46 then 0 else 0
            else if n < 48 then
              0
              else if n < 49 then 0 else 0
      else if n < 58 then
        if n < 54 then
          if n < 52 then
            if n < 51 then 0 else 0
            else if n < 53 then 0 else 0
          else if n < 56 then
            if n < 55 then 0 else 0
            else if n < 57 then 0 else 0
        else if n < 62 then
          if n < 60 then
            if n < 59 then 0 else 0
            else if n < 61 then 0 else 0
          else if n < 64 then
            if n < 63 then 0 else 0
            else if n < 65 then
              0
              else if n < 66 then 0 else 0

def w9 (n : ℕ) : ℤ :=
  if n < 33 then
    if n < 16 then
      if n < 8 then
        if n < 4 then
          if n < 2 then
            if n < 1 then 0 else 0
            else if n < 3 then 0 else 0
          else if n < 6 then
            if n < 5 then 1 else 0
            else if n < 7 then 0 else 0
        else if n < 12 then
          if n < 10 then
            if n < 9 then 0 else 0
            else if n < 11 then 0 else 0
          else if n < 14 then
            if n < 13 then 0 else 0
            else if n < 15 then 0 else 0
      else if n < 24 then
        if n < 20 then
          if n < 18 then
            if n < 17 then 0 else 0
            else if n < 19 then 0 else 0
          else if n < 22 then
            if n < 21 then 0 else 0
            else if n < 23 then 0 else 0
        else if n < 28 then
          if n < 26 then
            if n < 25 then 0 else 0
            else if n < 27 then 0 else 0
          else if n < 30 then
            if n < 29 then 0 else 0
            else if n < 31 then
              0
              else if n < 32 then 0 else 0
    else if n < 50 then
      if n < 41 then
        if n < 37 then
          if n < 35 then
            if n < 34 then 0 else 0
            else if n < 36 then 0 else 0
          else if n < 39 then
            if n < 38 then 0 else 0
            else if n < 40 then 0 else 0
        else if n < 45 then
          if n < 43 then
            if n < 42 then 1 else 0
            else if n < 44 then 0 else 0
          else if n < 47 then
            if n < 46 then 0 else 0
            else if n < 48 then
              0
              else if n < 49 then 0 else 0
      else if n < 58 then
        if n < 54 then
          if n < 52 then
            if n < 51 then 0 else 0
            else if n < 53 then 0 else 0
          else if n < 56 then
            if n < 55 then 0 else 0
            else if n < 57 then 0 else 0
        else if n < 62 then
          if n < 60 then
            if n < 59 then 0 else 0
            else if n < 61 then 0 else 0
          else if n < 64 then
            if n < 63 then 0 else 0
            else if n < 65 then
              0
              else if n < 66 then 0 else 0

def w10 (n : ℕ) : ℤ :=
  if n < 33 then
    if n < 16 then
      if n < 8 then
        if n < 4 then
          if n < 2 then
            if n < 1 then 0 else 0
            else if n < 3 then 0 else 0
          else if n < 6 then
            if n < 5 then 0 else 0
            else if n < 7 then 0 else 0
        else if n < 12 then
          if n < 10 then
            if n < 9 then 0 else 0
            else if n < 11 then 0 else 0
          else if n < 14 then
            if n < 13 then 0 else 0
            else if n < 15 then 0 else 0
      else if n < 24 then
        if n < 20 then
          if n < 18 then
            if n < 17 then 0 else 0
            else if n < 19 then 0 else 0
          else if n < 22 then
            if n < 21 then (-1) else 0
            else if n < 23 then 0 else 0
        else if n < 28 then
          if n < 26 then
            if n < 25 then 0 else 0
            else if n < 27 then 0 else 0
          else if n < 30 then
            if n < 29 then 0 else 0
            else if n < 31 then
              0
              else if n < 32 then 0 else 0
    else if n < 50 then
      if n < 41 then
        if n < 37 then
          if n < 35 then
            if n < 34 then 0 else 0
            else if n < 36 then 0 else 0
          else if n < 39 then
            if n < 38 then 0 else 0
            else if n < 40 then 0 else 0
        else if n < 45 then
          if n < 43 then
            if n < 42 then 0 else 0
            else if n < 44 then 0 else 1
          else if n < 47 then
            if n < 46 then 0 else 0
            else if n < 48 then
              0
              else if n < 49 then 0 else 0
      else if n < 58 then
        if n < 54 then
          if n < 52 then
            if n < 51 then 0 else 0
            else if n < 53 then 0 else 0
          else if n < 56 then
            if n < 55 then 0 else 0
            else if n < 57 then 0 else 0
        else if n < 62 then
          if n < 60 then
            if n < 59 then 0 else 0
            else if n < 61 then 0 else 0
          else if n < 64 then
            if n < 63 then 0 else 0
            else if n < 65 then
              0
              else if n < 66 then 0 else 0

def w11 (n : ℕ) : ℤ :=
  if n < 33 then
    if n < 16 then
      if n < 8 then
        if n < 4 then
          if n < 2 then
            if n < 1 then 0 else 0
            else if n < 3 then 0 else 0
          else if n < 6 then
            if n < 5 then 0 else 0
            else if n < 7 then 0 else 0
        else if n < 12 then
          if n < 10 then
            if n < 9 then 0 else 0
            else if n < 11 then 0 else 0
          else if n < 14 then
            if n < 13 then 0 else 0
            else if n < 15 then 0 else 0
      else if n < 24 then
        if n < 20 then
          if n < 18 then
            if n < 17 then 0 else 0
            else if n < 19 then 0 else 0
          else if n < 22 then
            if n < 21 then 0 else 0
            else if n < 23 then 0 else 0
        else if n < 28 then
          if n < 26 then
            if n < 25 then 0 else 0
            else if n < 27 then 0 else 0
          else if n < 30 then
            if n < 29 then 0 else 0
            else if n < 31 then
              0
              else if n < 32 then 0 else 0
    else if n < 50 then
      if n < 41 then
        if n < 37 then
          if n < 35 then
            if n < 34 then 0 else 1
            else if n < 36 then 0 else 0
          else if n < 39 then
            if n < 38 then 0 else 0
            else if n < 40 then 0 else 0
        else if n < 45 then
          if n < 43 then
            if n < 42 then 0 else 0
            else if n < 44 then 0 else 0
          else if n < 47 then
            if n < 46 then 0 else 0
            else if n < 48 then
              1
              else if n < 49 then 0 else 0
      else if n < 58 then
        if n < 54 then
          if n < 52 then
            if n < 51 then 0 else 0
            else if n < 53 then 0 else 0
          else if n < 56 then
            if n < 55 then 0 else 0
            else if n < 57 then 0 else 0
        else if n < 62 then
          if n < 60 then
            if n < 59 then 0 else 0
            else if n < 61 then 0 else 0
          else if n < 64 then
            if n < 63 then 0 else 0
            else if n < 65 then
              0
              else if n < 66 then 0 else 0

def w12 (n : ℕ) : ℤ :=
  if n < 33 then
    if n < 16 then
      if n < 8 then
        if n < 4 then
          if n < 2 then
            if n < 1 then 0 else 1
            else if n < 3 then 0 else 0
          else if n < 6 then
            if n < 5 then 0 else 0
            else if n < 7 then 0 else 0
        else if n < 12 then
          if n < 10 then
            if n < 9 then 0 else 0
            else if n < 11 then 0 else 1
          else if n < 14 then
            if n < 13 then 0 else 0
            else if n < 15 then 0 else 0
      else if n < 24 then
        if n < 20 then
          if n < 18 then
            if n < 17 then 0 else 0
            else if n < 19 then 0 else 0
          else if n < 22 then
            if n < 21 then 0 else 0
            else if n < 23 then 0 else 0
        else if n < 28 then
          if n < 26 then
            if n < 25 then 0 else 0
            else if n < 27 then 0 else 0
          else if n < 30 then
            if n < 29 then 0 else 0
            else if n < 31 then
              0
              else if n < 32 then 0 else 0
    else if n < 50 then
      if n < 41 then
        if n < 37 then
          if n < 35 then
            if n < 34 then 0 else 0
            else if n < 36 then 0 else 0
          else if n < 39 then
            if n < 38 then 0 else 0
            else if n < 40 then 0 else 0
        else if n < 45 then
          if n < 43 then
            if n < 42 then 0 else 0
            else if n < 44 then 0 else 0
          else if n < 47 then
            if n < 46 then 0 else 0
            else if n < 48 then
              0
              else if n < 49 then 0 else 0
      else if n < 58 then
        if n < 54 then
          if n < 52 then
            if n < 51 then 0 else 0
            else if n < 53 then 0 else 0
          else if n < 56 then
            if n < 55 then 0 else 0
            else if n < 57 then 0 else 0
        else if n < 62 then
          if n < 60 then
            if n < 59 then 0 else 0
            else if n < 61 then 0 else 0
          else if n < 64 then
            if n < 63 then 0 else 0
            else if n < 65 then
              0
              else if n < 66 then 0 else 0

def w13 (n : ℕ) : ℤ :=
  if n < 33 then
    if n < 16 then
      if n < 8 then
        if n < 4 then
          if n < 2 then
            if n < 1 then 0 else 0
            else if n < 3 then 0 else 0
          else if n < 6 then
            if n < 5 then 0 else 0
            else if n < 7 then 0 else 0
        else if n < 12 then
          if n < 10 then
            if n < 9 then 0 else 0
            else if n < 11 then 0 else 0
          else if n < 14 then
            if n < 13 then 0 else 0
            else if n < 15 then 0 else (-1)
      else if n < 24 then
        if n < 20 then
          if n < 18 then
            if n < 17 then 0 else 0
            else if n < 19 then 0 else 0
          else if n < 22 then
            if n < 21 then 0 else 0
            else if n < 23 then 0 else 0
        else if n < 28 then
          if n < 26 then
            if n < 25 then 0 else 0
            else if n < 27 then 0 else 0
          else if n < 30 then
            if n < 29 then 0 else 0
            else if n < 31 then
              0
              else if n < 32 then 0 else 0
    else if n < 50 then
      if n < 41 then
        if n < 37 then
          if n < 35 then
            if n < 34 then 0 else 0
            else if n < 36 then 0 else 0
          else if n < 39 then
            if n < 38 then 0 else 0
            else if n < 40 then 0 else 0
        else if n < 45 then
          if n < 43 then
            if n < 42 then 0 else 0
            else if n < 44 then 0 else 0
          else if n < 47 then
            if n < 46 then 0 else 0
            else if n < 48 then
              0
              else if n < 49 then 0 else 1
      else if n < 58 then
        if n < 54 then
          if n < 52 then
            if n < 51 then 0 else 0
            else if n < 53 then 0 else 0
          else if n < 56 then
            if n < 55 then 0 else 0
            else if n < 57 then 0 else 0
        else if n < 62 then
          if n < 60 then
            if n < 59 then 0 else 0
            else if n < 61 then 0 else 0
          else if n < 64 then
            if n < 63 then 0 else 0
            else if n < 65 then
              0
              else if n < 66 then 0 else 0

def factors : Weights := [
  (8019641215526814720,w0),
  (4662277948301656320,w1),
  (225997359879387571200,w2),
  (4149619185861821928960,w3),
  (3773915940663221760,w4),
  (135620837034053310720,w5),
  (5544494175127691520,w6),
  (589753584537049025280,w7),
  (192121780752247357440,w8),
  (218277557234646148800,w9),
  (141418913367121822080,w10),
  (380969596851063390720,w11),
  (267981966130520473920,w12),
  (170176643163445026240,w13)]

def gRow := gramRow 67 polys factors

lemma rows0 : Pack.sumN 8 gRow =
    ⟨true,-22280269903875325194681438719999999999999999999999999999999999999999999999999999999999999999999999998828185170562735599886865536000000000000000000000016060160290603979426486227199999999999999999999999899677411147443318325814310400000000000000000000001578715623041253048344386943999999999999999999999999999999999999999999999999999999999999999999999999981758917391183605726044428799999999999999999999999193028617352422134891199360000000000000000000000001429377537888549810734342399999999999999999999999785133366379365146264920230399999999999999999999999680564720005144120922664448000000000000000000000011302732024032517989659576640000000000000000000000027297846651173899002387609599999999999999999999999991622165387677478258049280000000000000000000000012341747107615689039734599680000000000000000000000249496344548914263259031654400000000000000000000001425967657049781461712260735999999999999999999999968714149719112694758091676160000000000000000000000167907265863513733522348415999999999999999999999996605633824857801494106298623999999999999999999999993590447916776721353620615360000000000000000000000245419274005790008561531775999999999999999999999999336816070265822750474881887999999999999999999999991453968811583027677919411200000000000000000000000035908426742017349725197696000000000000000000000000791261627490422868980762496000000000000000000000000000000000000000000000000000000000000000000000000004153990247940609577513267199999999999999999999999858140555074400580950511135999999999999999999999985281644890052173382921597439999999999999999999999999999999999999999999999999999999999999999999999999934189891628824824782280832000000000000000000000005713379430786766841654154240000000000000000000000000000000000000000000000000000000000000000000000000051703647543988118641062143999999999999999999999999999999999999999999999999999999999999999999999999980384760095687437967548825600000000000000000000000043842707657814779601465600000000000000000000000000000000000000000000000000000,755492926682171185810105605120⟩ := by decide +kernel

lemma rows8 : Pack.sumN 8 (fun i => gRow (8+i)) =
    ⟨true,-334942322956431632951984639999999999999999999999999999999999999999999999999999999999999999999999998939224279189655268717381471999999999999999999999999869233494838973469640099839999999999999999999999942188332804953415618125952000000000000000000000001844364723858059317394844672000000000000000000000000000000000000000000000000000000000000000000000000014072485495923945080948390400000000000000000000000032417539724121259338614016000000000000000000000009904268192253991587255882239999999999999999999999810334715533794188289953804799999999999999999999999337152972011121945511520895999999999999999999999996679955925526424636614608640000000000000000000000067120971002109251306352345599999999999999999999999710135480129181382872432352000000000000000000000020771420758318914971971115520000000000000000000000209502234883107431962652735999999999999999999999999797708271318800227721788671999999999999999999999994861446297896964716549344000000000000000000000000008333742291620262332232383999999999999999999999998801905106866812454449523071999999999999999999999994129327264954423449069680320000000000000000000000008489120042659859983109030399999999999999999999999411686645672674759145234464000000000000000000000001127796904841417695686320640000000000000000000000036571279976811719551020787200000000000000000000000853580772860463981135044351999999999999999999999999999999999999999999999999999999999999999999999999994467948524942597954675430399999999999999999999999999999999999999999999999999999999999999999999999988826556417791478647207288319999999999999999999999999999999999999999999999999999999999999999999999999379291625825781654975510784000000000000000000000005271779196020939872249013759999999999999999999999999999999999999999999999999999999999999999999999999973553577023689227965014911999999999999999999999999999999999999999999999999999999999999999999999999999458097609438331880434739200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,591221995114894823709556686720⟩ := by decide +kernel

lemma rows16 : Pack.sumN 8 (fun i => gRow (16+i)) =
    ⟨true,-1152836784383775432677683200000000000000000000000000347064204646686043675699199999999999999999999999903637321382946086516779264000000000000000000000004287470766818653395067806719999999999999999999999883782483888640914958803558400000000000000000000000377091160477989653835659520000000000000000000000006218943443416291196646639360000000000000000000000086207077478634328351029312000000000000000000000000597220459034933019191026176000000000000000000000003014725036833328486395340799999999999999999999999974550143885243128279456614399999999999999999999998956360552740493208197260160000000000000000000000010875716209105819155252495360000000000000000000000005393929870939068209707545599999999999999999999999195598156947893822125113472000000000000000000000001652925423634955530721147519999999999999999999999971024942836370393816427366400000000000000000000001075631580737894725672672511999999999999999999999996929781143077660623280479999999999999999999999999938876981283101462010909875200000000000000000000000134232992655568979782604543999999999999999999999983209576015215014648458021119999999999999999999999981610878075242135992291993600000000000000000000000017310595579870685216230655999999999999999999999995326881718661365130672550400000000000000000000000022587114180796197339370060800000000000000000000000972917407251093651461908992000000000000000000000000437240789001272681382481919999999999999999999999995892991440256398764055577600000000000000000000000001173176840175127616746367999999999999999999999999322408419903299129826718719999999999999999999999978120532847710404035236633599999999999999999999999889845604698198503455640704000000000000000000000000573691299373756524037524480000000000000000000000000401346228480733668278361599999999999999999999999858841008647765788532361087999999999999999999999999995097313087481794746874239999999999999999999999998855315789168879442443007999999999999999999999999996666297005577255017344768000000000000000000000000000000000000000000000000000,422960771992720423994273111040⟩ := by decide +kernel

lemma rows24 : Pack.sumN 8 (fun i => gRow (24+i)) =
    ⟨true,821056199538685461656912640000000000000000000000000095592620725532085876019200000000000000000000001252988057652979353150690432000000000000000000000000892106677112994594504887040000000000000000000000178823579677855729986137472000000000000000000000000223533652508858888817337728000000000000000000000009458165100642080362365196799999999999999999999999982239458268745305205199142400000000000000000000000001913296229298674745554303999999999999999999999989429052643549819829108462080000000000000000000000172447262985236324319168422400000000000000000000001527972538469582188252431359999999999999999999999992890757946679016106352257280000000000000000000000111378004354095053325442560000000000000000000000000393256753912111373290575359999999999999999999999977659655402739595546148757760000000000000000000000039993725244119254468588569599999999999999999999999629460559374787149482045440000000000000000000000000129220663198725807738923520000000000000000000000089996224214254550346311731199999999999999999999999446043240041551378309976320000000000000000000000010652162302218670099266090239999999999999999999999844351437836804661524939161600000000000000000000000151614113097602160300227328000000000000000000000002918275718070644967291632639999999999999999999999841433494511347136827430003199999999999999999999999521039617381322675529254271999999999999999999999992229479997989621799231804159999999999999999999999987984706268037237774313830399999999999999999999999999999999999999999999999999999999999999999999999986394893850581990511504067839999999999999999999999970961500597594439295645990400000000000000000000000178256067348816315606439295999999999999999999999995323824526778543304379256319999999999999999999999999311148275782790580590195200000000000000000000000001368400702844456588659968000000000000000000000000000000000000000000000000000000000000000000000000005309853110835577399239091200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,656203707084223921812163856640⟩ := by decide +kernel

lemma rows32 : Pack.sumN 8 (fun i => gRow (32+i)) =
    ⟨true,-1456512830438057024758202879999999999999999999999959104436969386772434583027199999999999999999999998694992103838790017330800640000000000000000000000004168239634735330476309799679999999999999999999999989542294731624022596785843200000000000000000000000294763273923486804645293567999999999999999999999993334056659962134486644581119999999999999999999999968621132577900288360322201599999999999999999999999166492817222271553871170048000000000000000000000006735179399802846304906851839999999999999999999999515936043128519545413246284799999999999999999999999239490435052146019353285376000000000000000000000008947950066247928417372528639999999999999999999999862625496132489630911111488000000000000000000000000091292078217657411411140736000000000000000000000001249290367967050822826265600000000000000000000000219826379824001006354613849599999999999999999999999857381258555976201521001472000000000000000000000002634287663124717711928058879999999999999999999999984301359453875759546011340799999999999999999999999976873504195041281160813567999999999999999999999996200831265358793512671907840000000000000000000000220431917613538550051211340800000000000000000000000129542096585861774193291263999999999999999999999999679080336919846797126649600000000000000000000000150353878950258454708091711999999999999999999999999986500490925081877965603711999999999999999999999997744078080219267637666566399999999999999999999999979412615207437249921795148800000000000000000000000000000000000000000000000000000000000000000000000006667675796566018906529045759999999999999999999999921531317784046280087413081599999999999999999999999939770964889503466729352320000000000000000000000002292796623962023542753223679999999999999999999999980217962018512672430361087999999999999999999999999991910520669862621217632383999999999999999999999999999999999999999999999999999999999999999999999999992578367198991394570613248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,618975149466928309395899074560⟩ := by decide +kernel

lemma rows40 : Pack.sumN 8 (fun i => gRow (40+i)) =
    ⟨true,1723671888407583788361726720000000000000000000000049146882835494067085592345600000000000000000000000596642820155550354582734975999999999999999999999985476101436287345244773336320000000000000000000000029934261715114644866820863999999999999999999999999570245605027088160307916800000000000000000000000009216670169534822324105022719999999999999999999999978987713425857853605366860800000000000000000000000352133485181586025565294591999999999999999999999997057187225098352665652753920000000000000000000000131163471241001950838529024000000000000000000000000176190637512272655278514815999999999999999999999977417932347622142209879629760000000000000000000000000692253805215188163103833599999999999999999999999447961705187278476071562111999999999999999999999997687482356764833109368411520000000000000000000000366354158768029098674858188799999999999999999999999136902525357453106117225600000000000000000000000009313599030767667573764080319999999999999999999999982921589118032435240146163199999999999999999999997806126640896475178809920255999999999999999999999995811868770837156959961951999999999999999999999999806736890849821447677280307200000000000000000000000373731196063045115649125376000000000000000000000003184851623119329018469236479999999999999999999999989945402804449755432186419200000000000000000000000160133519886783683205474432000000000000000000000005442220174155269990785850880000000000000000000000025543912991460973037364902400000000000000000000000000000000000000000000000000000000000000000000000002690150646680122875125564159999999999999999999999979027868647345444495751353600000000000000000000000486641755914841350284719103999999999999999999999996436104489859500275187600640000000000000000000000010339891045413175462091673600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019615239904312562032451174400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,673689028570461813334463786880⟩ := by decide +kernel

lemma rows48 : Pack.sumN 8 (fun i => gRow (48+i)) =
    ⟨true,3437104195603657581022563840000000000000000000000111669692380680424752467481600000000000000000000000238023483074483915714979743999999999999999999999999342191064289800875200940799999999999999999999999951292093211061220689187916800000000000000000000000125441202863777252786484480000000000000000000000004149234790709960701410851519999999999999999999999946175890356070664325187571199999999999999999999999924424619345261544557597824000000000000000000000003650935937677923851564509439999999999999999999999986092309696209144392711296000000000000000000000000030097090672826381492669567999999999999999999999989309286983703340774789166080000000000000000000000034432119098832151669302950399999999999999999999999020158160381918680109929984000000000000000000000010739751010264631440370799360000000000000000000000085385264277149302728022041600000000000000000000000008285769066861434536945920000000000000000000000002113955993692997594597318400000000000000000000000033008629248425447243422963199999999999999999999999237614704514468577285709311999999999999999999999989437026043458833185074108159999999999999999999999942674865759789442405062745599999999999999999999999830271983712010935802706943999999999999999999999999767981002502189749417488639999999999999999999999992622320307681580578178547200000000000000000000000003891768346202176828194048000000000000000000000014273155843802726546237760000000000000000000000000006490260300233550612783052800000000000000000000000000000000000000000000000000000000000000000000000001045555978881644387810231039999999999999999999999984270704987534699762046092800000000000000000000000264217097792988219686007167999999999999999999999987636942258028306029692392960000000000000000000000014906877665126357476076544000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,527473562181406053301118257920⟩ := by decide +kernel

lemma rows56 : Pack.sumN 8 (fun i => gRow (56+i)) =
    ⟨true,669324803539502220453826560000000000000000000000034650607336387183673528832000000000000000000000000570371301609717030728418432000000000000000000000002458072108246964357153364479999999999999999999999981355423159941532296012351999999999999999999999998149928430985543171106000128000000000000000000000007946231768085939704779772159999999999999999999999985282563405311614410721984000000000000000000000000503103080137174629780438144000000000000000000000001369903496544650856954654720000000000000000000000012597272261591693600546265600000000000000000000001162521004049129075009712767999999999999999999999993609379002988268247194536960000000000000000000000073184630337596910613685529599999999999999999999999751900634628513757374140416000000000000000000000000574923912551550216293506560000000000000000000000112080901288016532355464499199999999999999999999999788454842609347178451641343999999999999999999999994207998209036491389755745280000000000000000000000036459260594355741520698777599999999999999999999999940334481098234936329500927999999999999999999999998886129554843445028373205759999999999999999999999931502351094492269276917811200000000000000000000000173670322346894034678310271999999999999999999999998834178342694921974945429759999999999999999999999983513148798966943978396748799999999999999999999999873844464233400496646897152000000000000000000000005977131193011704860190833920000000000000000000000006670961732085461559871372800000000000000000000000000000000000000000000000000000000000000000000000001191155143200884089869231359999999999999999999999975149051516652686674173990400000000000000000000000133595883330046944158436479999999999999999999999997310341242126089570159430400000000000000000000000006231712894825416546196915200000000000000000000000023298290612053493365536768000000000000000000000000000000000000000000000000000000000000000000000000001869225759700384339534579200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,470888224224929995030968072960⟩ := by decide +kernel

lemma rows64 : Pack.sumN 3 (fun i => gRow (64+i)) =
    ⟨true,2354395976171367895296921600000000000000000000000002061910562231235072504153600000000000000000000000051170127373896152878206720000000000000000000000004255196850626419686144372480000000000000000000000002031982924106980292370278399999999999999999999999680470374855316958874823168000000000000000000000001389860172885754220590748159999999999999999999999926589485188334445159665382400000000000000000000000010268566211884506872442623999999999999999999999994746911886299887579177707520000000000000000000000110150734115136579024127334399999999999999999999999934738887795925675090600575999999999999999999999993913607343902724173000039679999999999999999999999984165678052001563144576384000000000000000000000000000000000000000000000000000000000000000000000000003710847412497466462146393599999999999999999999999988075778396271646394040601600000000000000000000000233650239739828051785638400000000000000000000000014207964940314855721075046399999999999999999999999971360925623590356502682175999999999999999999999999405699206369399564327141248000000000000000000000005578800087433204022303911679999999999999999999999843660470291697164689081062400000000000000000000000000000000000000000000000000000000000000000000000001290377156267000403308044799999999999999999999999979363866901614593288186137600000000000000000000000029435528406147190978134527999999999999999999999999850395223044170792721521920000000000000000000000009012497954621463892126310399999999999999999999999999999999999999999999999999999999999999999999999997863841592051428980485297919999999999999999999999999999999999999999999999999999999999999999999999999938216938261380619198631679999999999999999999999998208997404185831750491502080000000000000000000000004844144493022779458751283200000000000000000000000014024205251187248615718528000000000000000000000000000000000000000000000000000000000000000000000000004585311561966313617261504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,285028718769464054610484765440⟩ := by decide +kernel

lemma gram_exact : gramCode 67 polys factors =
    ⟨true,-16219008778392792338277358079999999999999999999999761826815438515015808289894399999999999999999999993656843085107500165396796608000000000000000000000031961436050433412009727032319999999999999999999999571753181884581563369000780800000000000000000000006345315515060204392327622399999999999999999999999967392838101519868370039629120000000000000000000000231384502299322284812203391999999999999999999999998197316386228542585770682112000000000000000000000034829558977608081406834329599999999999999999999998673503218627746316072494591999999999999999999999994382048521309169318860801792000000000000000000000080665390600017198687683579519999999999999999999999758585558008970982513447731200000000000000000000000375370626572587807820527968000000000000000000000045642723562718533590925259520000000000000000000000057960074118807260771751705600000000000000000000003359934831514175696254226687999999999999999999999943166925986201299722918445119999999999999999999999985672720093452686558240204799999999999999999999999682827155655094574436991743999999999999999999999966764195703513643668840956800000000000000000000001087025173904625569014863052799999999999999999999998366067792884677722599268351999999999999999999999981592063929351571187973099520000000000000000000000458542466525823711219302400000000000000000000000003015915400273206156355365119999999999999999999999980408936437217046329881277439999999999999999999999938225206174138169341579955199999999999999999999999859313731914575708567257503999999999999999999999990912688312916899221690257919999999999999999999999990242724882629413895032287999999999999999999999998142170344394235001008550912000000000000000000000038935436629165215850783733759999999999999999999999944985533872822886574932838399999999999999999999999837317857319220557786155263999999999999999999999999995097313087481794746874239999999999999999999999939896910356471206472553472000000000000000000000000040509004663392034618810368000000000000000000000000000000000000000000000000000,5001934084087200580999033217280⟩ := by
  change Pack.sumN 67 gRow = _
  rw [show (67:ℕ) = 64+3 from rfl,sumN_split,rows64]
  rw [show (64:ℕ) = 56+8 from rfl,sumN_split,rows56]
  rw [show (56:ℕ) = 48+8 from rfl,sumN_split,rows48]
  rw [show (48:ℕ) = 40+8 from rfl,sumN_split,rows40]
  rw [show (40:ℕ) = 32+8 from rfl,sumN_split,rows32]
  rw [show (32:ℕ) = 24+8 from rfl,sumN_split,rows24]
  rw [show (24:ℕ) = 16+8 from rfl,sumN_split,rows16]
  rw [show (16:ℕ) = 8+8 from rfl,sumN_split,rows8]
  rw [rows0]
  decide +kernel

end EG1

end Spread.Eight.Five
