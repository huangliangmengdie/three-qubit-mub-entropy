module

public import Spread.Pent

/-! Computational hints only. Every suggested transformation is checked
against both five-element multisets before its number is used. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Five.Hints
open F8

structure Move where
  idx : ℕ
  u : F8
  iterate : ℕ
  exchange : Bool

def representative (n : ℕ) : Pent × Pent :=
  if n < 20 then
    if n < 10 then
      if n < 5 then
        if n < 2 then
          if n < 1 then (⟨e0,e0,e0,e0,e0⟩,⟨e0,e0,e0,e0,e0⟩) else (⟨e0,e0,e0,e0,e0⟩,⟨e0,e1,e1,e1,e1⟩)
          else if n < 3 then
            (⟨e0,e0,e0,e0,e0⟩,⟨e1,e1,e2,e4,e6⟩)
            else if n < 4 then (⟨e0,e1,e1,e1,e1⟩,⟨e0,e1,e1,e1,e1⟩) else (⟨e0,e1,e1,e1,e1⟩,⟨e0,e2,e2,e2,e2⟩)
        else if n < 7 then
          if n < 6 then (⟨e0,e1,e1,e1,e1⟩,⟨e1,e1,e2,e4,e6⟩) else (⟨e0,e1,e1,e1,e1⟩,⟨e1,e2,e3,e5,e5⟩)
          else if n < 8 then
            (⟨e0,e1,e1,e1,e1⟩,⟨e2,e2,e3,e4,e7⟩)
            else if n < 9 then (⟨e1,e1,e2,e4,e6⟩,⟨e1,e1,e2,e4,e6⟩) else (⟨e1,e1,e2,e4,e6⟩,⟨e1,e2,e3,e5,e5⟩)
      else if n < 15 then
        if n < 12 then
          if n < 11 then (⟨e0,e0,e0,e1,e1⟩,⟨e0,e0,e0,e1,e1⟩) else (⟨e0,e0,e0,e1,e1⟩,⟨e0,e0,e2,e4,e6⟩)
          else if n < 13 then
            (⟨e0,e0,e0,e1,e1⟩,⟨e0,e1,e3,e5,e7⟩)
            else if n < 14 then (⟨e0,e0,e0,e1,e1⟩,⟨e0,e2,e2,e3,e3⟩) else (⟨e0,e0,e0,e1,e1⟩,⟨e1,e2,e2,e6,e7⟩)
        else if n < 17 then
          if n < 16 then (⟨e0,e0,e0,e1,e1⟩,⟨e2,e5,e7,e7,e7⟩) else (⟨e0,e0,e2,e4,e6⟩,⟨e0,e0,e2,e4,e6⟩)
          else if n < 18 then
            (⟨e0,e0,e2,e4,e6⟩,⟨e0,e1,e3,e5,e7⟩)
            else if n < 19 then (⟨e0,e0,e2,e4,e6⟩,⟨e0,e2,e2,e3,e3⟩) else (⟨e0,e0,e2,e4,e6⟩,⟨e1,e2,e2,e6,e7⟩)
    else if n < 30 then
      if n < 25 then
        if n < 22 then
          if n < 21 then (⟨e0,e0,e2,e4,e6⟩,⟨e2,e5,e7,e7,e7⟩) else (⟨e0,e1,e3,e5,e7⟩,⟨e0,e1,e3,e5,e7⟩)
          else if n < 23 then
            (⟨e0,e1,e3,e5,e7⟩,⟨e0,e2,e2,e3,e3⟩)
            else if n < 24 then (⟨e0,e1,e3,e5,e7⟩,⟨e1,e2,e2,e6,e7⟩) else (⟨e0,e1,e3,e5,e7⟩,⟨e2,e5,e7,e7,e7⟩)
        else if n < 27 then
          if n < 26 then (⟨e0,e2,e2,e3,e3⟩,⟨e0,e2,e2,e3,e3⟩) else (⟨e0,e2,e2,e3,e3⟩,⟨e0,e4,e4,e5,e5⟩)
          else if n < 28 then
            (⟨e0,e2,e2,e3,e3⟩,⟨e1,e2,e2,e6,e7⟩)
            else if n < 29 then (⟨e0,e2,e2,e3,e3⟩,⟨e1,e2,e3,e4,e4⟩) else (⟨e0,e2,e2,e3,e3⟩,⟨e1,e4,e5,e6,e6⟩)
      else if n < 35 then
        if n < 32 then
          if n < 31 then (⟨e0,e2,e2,e3,e3⟩,⟨e2,e5,e7,e7,e7⟩) else (⟨e0,e2,e2,e3,e3⟩,⟨e3,e3,e3,e4,e7⟩)
          else if n < 33 then
            (⟨e0,e2,e2,e3,e3⟩,⟨e3,e5,e5,e5,e6⟩)
            else if n < 34 then (⟨e1,e2,e2,e6,e7⟩,⟨e1,e2,e2,e6,e7⟩) else (⟨e1,e2,e2,e6,e7⟩,⟨e1,e2,e3,e4,e4⟩)
        else if n < 37 then
          if n < 36 then (⟨e1,e2,e2,e6,e7⟩,⟨e2,e5,e7,e7,e7⟩) else (⟨e1,e2,e2,e6,e7⟩,⟨e3,e3,e3,e4,e7⟩)
          else if n < 38 then
            (⟨e1,e2,e2,e6,e7⟩,⟨e3,e5,e5,e5,e6⟩)
            else if n < 39 then (⟨e2,e5,e7,e7,e7⟩,⟨e2,e5,e7,e7,e7⟩) else (⟨e2,e5,e7,e7,e7⟩,⟨e3,e3,e3,e4,e7⟩)

def multiplier : F8 → F8
  | e0 => e1
  | e1 => e1
  | e2 => e3
  | e3 => e4
  | e4 => e5
  | e5 => e6
  | e6 => e7
  | e7 => e2

def digit : F8 → ℕ
  | e0 => 1
  | e1 => 8
  | e2 => 64
  | e3 => 512
  | e4 => 4096
  | e5 => 32768
  | e6 => 262144
  | e7 => 2097152

def classNumber (n : ℕ) : ℕ :=
  if n < 303616 then
    if n < 8776 then
      if n < 257 then
        if n < 19 then
          0
          else if n < 33 then 1 else 3
        else if n < 1153 then
          5
          else if n < 2049 then 6 else 7
      else if n < 73729 then
        if n < 16385 then
          16
          else if n < 66120 then 8 else 17
        else if n < 266306 then
          if n < 131073 then 9 else 10
          else if n < 266320 then 2 else 14
    else if n < 2359432 then
      if n < 1048577 then
        if n < 360960 then
          25
          else if n < 561160 then 26 else 19
        else if n < 2102784 then
          if n < 2101888 then 11 else 21
          else if n < 2130441 then 24 else 4
      else if n < 4231176 then
        if n < 2360328 then
          15
          else if n < 2654272 then 18 else 22
        else if n < 6324288 then
          if n < 4718593 then 20 else 12
          else if n < 8388609 then 23 else 13

def moves (n : ℕ) : Move :=
  if n < 364 then
    if n < 188 then
      if n < 94 then
        if n < 46 then
          if n < 20 then
            if n < 10 then
              if n < 5 then
                if n < 3 then ⟨0,e1,0,false⟩ else ⟨1,e1,0,false⟩
                else if n < 7 then
                  ⟨1,e5,0,false⟩
                  else if n < 8 then ⟨1,e6,0,false⟩ else ⟨1,e7,0,false⟩
              else if n < 14 then
                if n < 11 then
                  ⟨1,e2,0,false⟩
                  else if n < 13 then ⟨1,e3,0,false⟩ else ⟨1,e4,0,false⟩
                else if n < 17 then
                  ⟨2,e1,0,false⟩
                  else if n < 18 then ⟨2,e2,0,false⟩ else ⟨2,e6,0,false⟩
            else if n < 31 then
              if n < 25 then
                if n < 21 then
                  ⟨2,e4,0,false⟩
                  else if n < 22 then ⟨2,e5,0,false⟩ else ⟨2,e3,0,false⟩
                else if n < 28 then
                  ⟨2,e7,0,false⟩
                  else if n < 29 then ⟨10,e1,0,false⟩ else ⟨11,e1,0,false⟩
              else if n < 39 then
                if n < 33 then
                  ⟨12,e1,0,false⟩
                  else if n < 36 then ⟨13,e1,0,false⟩ else ⟨13,e1,2,false⟩
                else if n < 42 then
                  ⟨13,e1,1,false⟩
                  else if n < 43 then ⟨14,e1,0,false⟩ else ⟨14,e1,2,false⟩
          else if n < 70 then
            if n < 56 then
              if n < 51 then
                if n < 50 then ⟨14,e1,1,false⟩ else ⟨15,e1,0,false⟩
                else if n < 53 then
                  ⟨15,e1,2,false⟩
                  else if n < 55 then ⟨15,e1,1,false⟩ else ⟨11,e1,0,true⟩
              else if n < 63 then
                if n < 58 then
                  ⟨16,e1,0,false⟩
                  else if n < 60 then ⟨17,e1,0,false⟩ else ⟨18,e1,0,false⟩
                else if n < 66 then
                  ⟨18,e1,2,false⟩
                  else if n < 69 then ⟨18,e1,1,false⟩ else ⟨19,e1,0,false⟩
            else if n < 84 then
              if n < 78 then
                if n < 73 then
                  ⟨19,e1,2,false⟩
                  else if n < 77 then ⟨19,e1,1,false⟩ else ⟨20,e1,0,false⟩
                else if n < 80 then
                  ⟨20,e1,2,false⟩
                  else if n < 81 then ⟨20,e1,1,false⟩ else ⟨1,e1,0,true⟩
              else if n < 89 then
                if n < 86 then
                  ⟨3,e1,0,false⟩
                  else if n < 88 then ⟨4,e1,0,false⟩ else ⟨4,e6,1,true⟩
                else if n < 91 then
                  ⟨4,e1,2,false⟩
                  else if n < 92 then ⟨4,e2,0,true⟩ else ⟨4,e1,1,false⟩
        else if n < 142 then
          if n < 114 then
            if n < 102 then
              if n < 98 then
                if n < 95 then ⟨4,e4,2,true⟩ else ⟨5,e1,0,false⟩
                else if n < 99 then
                  ⟨6,e1,0,false⟩
                  else if n < 101 then ⟨6,e1,1,false⟩ else ⟨6,e1,2,false⟩
              else if n < 109 then
                if n < 103 then
                  ⟨7,e1,0,false⟩
                  else if n < 106 then ⟨7,e1,1,false⟩ else ⟨7,e1,2,false⟩
                else if n < 110 then
                  ⟨12,e1,0,true⟩
                  else if n < 112 then ⟨17,e1,0,true⟩ else ⟨21,e1,0,false⟩
            else if n < 131 then
              if n < 123 then
                if n < 117 then
                  ⟨22,e1,0,false⟩
                  else if n < 120 then ⟨22,e1,2,false⟩ else ⟨22,e1,1,false⟩
                else if n < 124 then
                  ⟨23,e1,0,false⟩
                  else if n < 127 then ⟨23,e1,2,false⟩ else ⟨23,e1,1,false⟩
              else if n < 135 then
                if n < 132 then
                  ⟨24,e1,0,false⟩
                  else if n < 134 then ⟨24,e1,2,false⟩ else ⟨24,e1,1,false⟩
                else if n < 138 then
                  ⟨1,e5,0,true⟩
                  else if n < 140 then ⟨4,e1,0,true⟩ else ⟨3,e5,0,false⟩
          else if n < 160 then
            if n < 149 then
              if n < 145 then
                if n < 143 then ⟨4,e5,2,false⟩ else ⟨4,e5,0,false⟩
                else if n < 146 then
                  ⟨4,e2,2,true⟩
                  else if n < 148 then ⟨4,e3,1,true⟩ else ⟨4,e5,1,false⟩
              else if n < 155 then
                if n < 152 then
                  ⟨6,e5,0,false⟩
                  else if n < 153 then ⟨6,e5,2,false⟩ else ⟨7,e5,2,false⟩
                else if n < 156 then
                  ⟨7,e5,1,false⟩
                  else if n < 157 then ⟨5,e5,0,false⟩ else ⟨6,e5,1,false⟩
            else if n < 174 then
              if n < 166 then
                if n < 163 then
                  ⟨7,e5,0,false⟩
                  else if n < 164 then ⟨13,e1,0,true⟩ else ⟨18,e1,0,true⟩
                else if n < 168 then
                  ⟨22,e1,0,true⟩
                  else if n < 171 then ⟨25,e1,0,false⟩ else ⟨26,e1,0,false⟩
              else if n < 181 then
                if n < 177 then
                  ⟨26,e1,1,true⟩
                  else if n < 178 then ⟨27,e1,0,false⟩ else ⟨28,e1,0,false⟩
                else if n < 185 then
                  ⟨29,e1,0,false⟩
                  else if n < 186 then ⟨30,e1,0,false⟩ else ⟨31,e1,0,false⟩
      else if n < 277 then
        if n < 229 then
          if n < 207 then
            if n < 197 then
              if n < 192 then
                if n < 189 then ⟨32,e1,0,false⟩ else ⟨1,e6,0,true⟩
                else if n < 194 then
                  ⟨4,e6,1,false⟩
                  else if n < 196 then ⟨4,e5,2,true⟩ else ⟨3,e6,0,false⟩
              else if n < 202 then
                if n < 199 then
                  ⟨4,e7,0,true⟩
                  else if n < 200 then ⟨4,e2,1,true⟩ else ⟨4,e6,0,false⟩
                else if n < 203 then
                  ⟨4,e6,2,false⟩
                  else if n < 206 then ⟨7,e6,1,false⟩ else ⟨6,e6,1,false⟩
            else if n < 219 then
              if n < 211 then
                if n < 209 then
                  ⟨5,e6,0,false⟩
                  else if n < 210 then ⟨7,e6,2,false⟩ else ⟨6,e6,2,false⟩
                else if n < 214 then
                  ⟨7,e6,0,false⟩
                  else if n < 216 then ⟨6,e6,0,false⟩ else ⟨1,e7,0,true⟩
              else if n < 224 then
                if n < 221 then
                  ⟨4,e1,2,true⟩
                  else if n < 223 then ⟨4,e5,0,true⟩ else ⟨4,e7,0,false⟩
                else if n < 226 then
                  ⟨3,e7,0,false⟩
                  else if n < 227 then ⟨4,e7,1,false⟩ else ⟨4,e7,2,false⟩
          else if n < 249 then
            if n < 237 then
              if n < 233 then
                if n < 230 then ⟨4,e4,1,true⟩ else ⟨6,e7,2,false⟩
                else if n < 234 then
                  ⟨7,e7,1,false⟩
                  else if n < 236 then ⟨7,e7,0,false⟩ else ⟨6,e7,1,false⟩
              else if n < 244 then
                if n < 238 then
                  ⟨6,e7,0,false⟩
                  else if n < 241 then ⟨7,e7,2,false⟩ else ⟨5,e7,0,false⟩
                else if n < 245 then
                  ⟨13,e1,2,true⟩
                  else if n < 247 then ⟨18,e1,2,true⟩ else ⟨22,e1,2,true⟩
            else if n < 266 then
              if n < 258 then
                if n < 252 then
                  ⟨26,e1,0,true⟩
                  else if n < 255 then ⟨25,e1,2,false⟩ else ⟨26,e1,2,false⟩
                else if n < 259 then
                  ⟨29,e1,2,false⟩
                  else if n < 262 then ⟨27,e1,2,false⟩ else ⟨28,e1,2,false⟩
              else if n < 270 then
                if n < 267 then
                  ⟨32,e1,2,false⟩
                  else if n < 269 then ⟨30,e1,2,false⟩ else ⟨31,e1,2,false⟩
                else if n < 273 then
                  ⟨1,e2,0,true⟩
                  else if n < 275 then ⟨4,e2,0,false⟩ else ⟨4,e2,2,false⟩
        else if n < 317 then
          if n < 295 then
            if n < 284 then
              if n < 280 then
                if n < 278 then ⟨4,e2,1,false⟩ else ⟨4,e7,1,true⟩
                else if n < 281 then
                  ⟨3,e2,0,false⟩
                  else if n < 283 then ⟨4,e3,2,true⟩ else ⟨4,e4,0,true⟩
              else if n < 290 then
                if n < 287 then
                  ⟨7,e2,0,false⟩
                  else if n < 288 then ⟨5,e2,0,false⟩ else ⟨7,e2,1,false⟩
                else if n < 291 then
                  ⟨6,e2,0,false⟩
                  else if n < 292 then ⟨7,e2,2,false⟩ else ⟨6,e2,2,false⟩
            else if n < 307 then
              if n < 302 then
                if n < 297 then
                  ⟨6,e2,1,false⟩
                  else if n < 300 then ⟨1,e3,0,true⟩ else ⟨4,e1,1,true⟩
                else if n < 304 then
                  ⟨4,e3,1,false⟩
                  else if n < 305 then ⟨4,e6,0,true⟩ else ⟨4,e7,2,true⟩
              else if n < 311 then
                if n < 308 then
                  ⟨4,e3,2,false⟩
                  else if n < 310 then ⟨3,e3,0,false⟩ else ⟨4,e3,0,false⟩
                else if n < 314 then
                  ⟨6,e3,1,false⟩
                  else if n < 315 then ⟨7,e3,2,false⟩ else ⟨6,e3,0,false⟩
          else if n < 340 then
            if n < 326 then
              if n < 319 then
                if n < 318 then ⟨7,e3,0,false⟩ else ⟨7,e3,1,false⟩
                else if n < 322 then
                  ⟨5,e3,0,false⟩
                  else if n < 325 then ⟨6,e3,2,false⟩ else ⟨13,e1,1,true⟩
              else if n < 333 then
                if n < 328 then
                  ⟨18,e1,1,true⟩
                  else if n < 330 then ⟨22,e1,1,true⟩ else ⟨26,e1,1,false⟩
                else if n < 336 then
                  ⟨26,e1,2,true⟩
                  else if n < 339 then ⟨25,e1,1,false⟩ else ⟨28,e1,1,false⟩
            else if n < 354 then
              if n < 348 then
                if n < 343 then
                  ⟨29,e1,1,false⟩
                  else if n < 347 then ⟨27,e1,1,false⟩ else ⟨31,e1,1,false⟩
                else if n < 350 then
                  ⟨32,e1,1,false⟩
                  else if n < 351 then ⟨30,e1,1,false⟩ else ⟨1,e4,0,true⟩
              else if n < 359 then
                if n < 356 then
                  ⟨4,e4,2,false⟩
                  else if n < 358 then ⟨4,e5,1,true⟩ else ⟨4,e6,2,true⟩
                else if n < 361 then
                  ⟨4,e4,1,false⟩
                  else if n < 362 then ⟨4,e4,0,false⟩ else ⟨4,e3,0,true⟩
    else if n < 547 then
      if n < 458 then
        if n < 406 then
          if n < 385 then
            if n < 372 then
              if n < 368 then
                if n < 365 then ⟨3,e4,0,false⟩ else ⟨7,e4,2,false⟩
                else if n < 369 then
                  ⟨7,e4,0,false⟩
                  else if n < 371 then ⟨6,e4,2,false⟩ else ⟨5,e4,0,false⟩
              else if n < 378 then
                if n < 373 then
                  ⟨6,e4,1,false⟩
                  else if n < 376 then ⟨6,e4,0,false⟩ else ⟨7,e4,1,false⟩
                else if n < 381 then
                  ⟨2,e1,0,true⟩
                  else if n < 383 then ⟨5,e1,0,true⟩ else ⟨6,e5,0,true⟩
            else if n < 395 then
              if n < 389 then
                if n < 386 then
                  ⟨7,e6,1,true⟩
                  else if n < 388 then ⟨6,e7,2,true⟩ else ⟨7,e2,0,true⟩
                else if n < 391 then
                  ⟨6,e3,1,true⟩
                  else if n < 392 then ⟨7,e4,2,true⟩ else ⟨8,e1,0,false⟩
              else if n < 399 then
                if n < 396 then
                  ⟨9,e1,0,false⟩
                  else if n < 398 then ⟨9,e1,1,false⟩ else ⟨9,e1,2,false⟩
                else if n < 400 then
                  ⟨9,e5,0,true⟩
                  else if n < 403 then ⟨9,e3,1,true⟩ else ⟨9,e7,2,true⟩
          else if n < 431 then
            if n < 417 then
              if n < 409 then
                if n < 407 then ⟨14,e1,0,true⟩ else ⟨19,e1,0,true⟩
                else if n < 411 then
                  ⟨23,e1,0,true⟩
                  else if n < 414 then ⟨27,e1,0,true⟩ else ⟨29,e1,2,true⟩
              else if n < 424 then
                if n < 420 then
                  ⟨28,e1,1,true⟩
                  else if n < 421 then ⟨33,e1,0,false⟩ else ⟨34,e1,0,false⟩
                else if n < 428 then
                  ⟨34,e1,1,true⟩
                  else if n < 429 then ⟨35,e1,0,false⟩ else ⟨36,e1,0,false⟩
            else if n < 444 then
              if n < 436 then
                if n < 433 then
                  ⟨37,e1,0,false⟩
                  else if n < 434 then ⟨14,e1,2,true⟩ else ⟨19,e1,2,true⟩
                else if n < 438 then
                  ⟨23,e1,2,true⟩
                  else if n < 441 then ⟨28,e1,0,true⟩ else ⟨27,e1,2,true⟩
              else if n < 451 then
                if n < 447 then
                  ⟨29,e1,1,true⟩
                  else if n < 448 then ⟨34,e1,0,true⟩ else ⟨33,e1,2,false⟩
                else if n < 455 then
                  ⟨34,e1,2,false⟩
                  else if n < 456 then ⟨37,e1,2,false⟩ else ⟨35,e1,2,false⟩
        else if n < 499 then
          if n < 477 then
            if n < 467 then
              if n < 462 then
                if n < 459 then ⟨36,e1,2,false⟩ else ⟨2,e2,0,true⟩
                else if n < 464 then
                  ⟨6,e1,0,true⟩
                  else if n < 466 then ⟨6,e5,2,true⟩ else ⟨6,e6,1,true⟩
              else if n < 472 then
                if n < 469 then
                  ⟨7,e7,1,true⟩
                  else if n < 470 then ⟨5,e2,0,true⟩ else ⟨7,e3,2,true⟩
                else if n < 473 then
                  ⟨7,e4,0,true⟩
                  else if n < 476 then ⟨9,e1,0,true⟩ else ⟨8,e2,0,false⟩
            else if n < 489 then
              if n < 481 then
                if n < 479 then
                  ⟨9,e6,1,true⟩
                  else if n < 480 then ⟨9,e2,0,false⟩ else ⟨9,e5,2,true⟩
                else if n < 484 then
                  ⟨9,e2,2,false⟩
                  else if n < 486 then ⟨9,e2,1,false⟩ else ⟨2,e6,0,true⟩
              else if n < 494 then
                if n < 491 then
                  ⟨6,e1,1,true⟩
                  else if n < 493 then ⟨7,e5,2,true⟩ else ⟨5,e6,0,true⟩
                else if n < 496 then
                  ⟨7,e7,0,true⟩
                  else if n < 497 then ⟨7,e2,1,true⟩ else ⟨6,e3,0,true⟩
          else if n < 519 then
            if n < 507 then
              if n < 503 then
                if n < 500 then ⟨6,e4,2,true⟩ else ⟨9,e1,1,true⟩
                else if n < 504 then
                  ⟨9,e6,1,false⟩
                  else if n < 506 then ⟨8,e6,0,false⟩ else ⟨9,e4,2,true⟩
              else if n < 514 then
                if n < 508 then
                  ⟨9,e6,2,false⟩
                  else if n < 511 then ⟨9,e3,0,true⟩ else ⟨9,e6,0,false⟩
                else if n < 515 then
                  ⟨14,e1,1,true⟩
                  else if n < 517 then ⟨19,e1,1,true⟩ else ⟨23,e1,1,true⟩
            else if n < 536 then
              if n < 528 then
                if n < 522 then
                  ⟨29,e1,0,true⟩
                  else if n < 525 then ⟨28,e1,2,true⟩ else ⟨27,e1,1,true⟩
                else if n < 529 then
                  ⟨34,e1,1,false⟩
                  else if n < 532 then ⟨34,e1,2,true⟩ else ⟨33,e1,1,false⟩
              else if n < 540 then
                if n < 537 then
                  ⟨36,e1,1,false⟩
                  else if n < 539 then ⟨37,e1,1,false⟩ else ⟨35,e1,1,false⟩
                else if n < 543 then
                  ⟨2,e4,0,true⟩
                  else if n < 545 then ⟨6,e1,2,true⟩ else ⟨7,e5,1,true⟩
      else if n < 630 then
        if n < 587 then
          if n < 565 then
            if n < 554 then
              if n < 550 then
                if n < 548 then ⟨7,e6,2,true⟩ else ⟨6,e7,1,true⟩
                else if n < 551 then
                  ⟨6,e2,0,true⟩
                  else if n < 553 then ⟨7,e3,0,true⟩ else ⟨5,e4,0,true⟩
              else if n < 560 then
                if n < 557 then
                  ⟨9,e1,2,true⟩
                  else if n < 558 then ⟨9,e2,0,true⟩ else ⟨9,e4,2,false⟩
                else if n < 561 then
                  ⟨8,e4,0,false⟩
                  else if n < 562 then ⟨9,e4,1,false⟩ else ⟨9,e4,0,false⟩
            else if n < 577 then
              if n < 572 then
                if n < 567 then
                  ⟨9,e7,1,true⟩
                  else if n < 570 then ⟨2,e5,0,true⟩ else ⟨7,e1,0,true⟩
                else if n < 574 then
                  ⟨5,e5,0,true⟩
                  else if n < 575 then ⟨6,e6,2,true⟩ else ⟨6,e7,0,true⟩
              else if n < 581 then
                if n < 578 then
                  ⟨7,e2,2,true⟩
                  else if n < 580 then ⟨7,e3,1,true⟩ else ⟨6,e4,1,true⟩
                else if n < 584 then
                  ⟨9,e5,0,false⟩
                  else if n < 585 then ⟨9,e5,2,false⟩ else ⟨9,e6,2,true⟩
          else if n < 607 then
            if n < 597 then
              if n < 589 then
                if n < 588 then ⟨9,e4,1,true⟩ else ⟨8,e5,0,false⟩
                else if n < 592 then
                  ⟨9,e5,1,false⟩
                  else if n < 594 then ⟨9,e7,0,true⟩ else ⟨2,e3,0,true⟩
              else if n < 602 then
                if n < 599 then
                  ⟨7,e1,1,true⟩
                  else if n < 601 then ⟨6,e5,1,true⟩ else ⟨7,e6,0,true⟩
                else if n < 604 then
                  ⟨7,e7,2,true⟩
                  else if n < 605 then ⟨6,e2,2,true⟩ else ⟨5,e3,0,true⟩
            else if n < 616 then
              if n < 612 then
                if n < 608 then
                  ⟨6,e4,0,true⟩
                  else if n < 611 then ⟨9,e3,1,false⟩ else ⟨9,e2,2,true⟩
                else if n < 614 then
                  ⟨9,e3,0,false⟩
                  else if n < 615 then ⟨9,e4,0,true⟩ else ⟨9,e5,1,true⟩
              else if n < 623 then
                if n < 619 then
                  ⟨8,e3,0,false⟩
                  else if n < 622 then ⟨9,e3,2,false⟩ else ⟨15,e1,0,true⟩
                else if n < 625 then
                  ⟨20,e1,0,true⟩
                  else if n < 627 then ⟨24,e1,0,true⟩ else ⟨30,e1,0,true⟩
        else if n < 682 then
          if n < 654 then
            if n < 644 then
              if n < 636 then
                if n < 633 then ⟨32,e1,2,true⟩ else ⟨31,e1,1,true⟩
                else if n < 637 then
                  ⟨35,e1,0,true⟩
                  else if n < 640 then ⟨37,e1,2,true⟩ else ⟨36,e1,1,true⟩
              else if n < 649 then
                if n < 645 then
                  ⟨38,e1,0,false⟩
                  else if n < 647 then ⟨39,e1,0,false⟩ else ⟨39,e1,1,true⟩
                else if n < 650 then
                  ⟨15,e1,2,true⟩
                  else if n < 652 then ⟨20,e1,2,true⟩ else ⟨24,e1,2,true⟩
            else if n < 671 then
              if n < 663 then
                if n < 657 then
                  ⟨31,e1,0,true⟩
                  else if n < 660 then ⟨30,e1,2,true⟩ else ⟨32,e1,1,true⟩
                else if n < 664 then
                  ⟨36,e1,0,true⟩
                  else if n < 667 then ⟨35,e1,2,true⟩ else ⟨37,e1,1,true⟩
              else if n < 675 then
                if n < 672 then
                  ⟨39,e1,0,true⟩
                  else if n < 674 then ⟨38,e1,2,false⟩ else ⟨39,e1,2,false⟩
                else if n < 678 then
                  ⟨2,e7,0,true⟩
                  else if n < 680 then ⟨7,e1,2,true⟩ else ⟨7,e5,0,true⟩
          else if n < 703 then
            if n < 692 then
              if n < 686 then
                if n < 683 then
                  ⟨6,e6,0,true⟩
                  else if n < 685 then ⟨5,e7,0,true⟩ else ⟨6,e2,1,true⟩
                else if n < 688 then
                  ⟨6,e3,2,true⟩
                  else if n < 689 then ⟨7,e4,1,true⟩ else ⟨9,e7,2,false⟩
              else if n < 696 then
                if n < 693 then
                  ⟨9,e2,1,true⟩
                  else if n < 695 then ⟨9,e6,0,true⟩ else ⟨9,e7,1,false⟩
                else if n < 697 then
                  ⟨9,e7,0,false⟩
                  else if n < 700 then ⟨9,e3,2,true⟩ else ⟨8,e7,0,false⟩
            else if n < 717 then
              if n < 708 then
                if n < 704 then
                  ⟨15,e1,1,true⟩
                  else if n < 706 then ⟨20,e1,1,true⟩ else ⟨24,e1,1,true⟩
                else if n < 711 then
                  ⟨32,e1,0,true⟩
                  else if n < 714 then ⟨31,e1,2,true⟩ else ⟨30,e1,1,true⟩
              else if n < 725 then
                if n < 718 then
                  ⟨37,e1,0,true⟩
                  else if n < 721 then ⟨36,e1,2,true⟩ else ⟨35,e1,1,true⟩
                else if n < 726 then
                  ⟨39,e1,1,false⟩
                  else if n < 728 then ⟨39,e1,2,true⟩ else ⟨38,e1,1,false⟩

def num (a : Pent) : ℕ := classNumber (digit a.i + digit a.j + digit a.k + digit a.l + digit a.m)

def hint (a b : Pent) : Move :=
  let u := multiplier a.τ
  let h (p : Pent) := num (p.map fun z => u*(z+a.σ))
  let r := moves (h a * 27 + h b)
  { r with u := r.u*u }

end Spread.Eight.Five.Hints
