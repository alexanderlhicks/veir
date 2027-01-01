// RUN: VEIR_ROUNDTRIP
// RUN: MLIR_UNREGISTERED_ROUNDTRIP

// The printer shows the `i8` and `i64` values with their top bit set as negative numbers, and
// `1 : i1` as `true`, as it does for `arith.constant`.
// It shows the `ui64` exponent in decimal.
"builtin.module"() ({
  "func.func"() <{function_type = (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<64, 0x1b>, !binary_field.elem<1, 0x1>) -> (), sym_name = "main"}> ({
    ^bb0(%a : !binary_field.elem<8, 0x1b>, %b : !binary_field.elem<8, 0x1b>, %x : !binary_field.elem<64, 0x1b>, %y : !binary_field.elem<1, 0x1>):
      %0 = "binary_field.add"(%a, %b) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
      %1 = "binary_field.add"(%x, %x) : (!binary_field.elem<64, 0x1b>, !binary_field.elem<64, 0x1b>) -> !binary_field.elem<64, 0x1b>
      %2 = "binary_field.add"(%y, %y) : (!binary_field.elem<1, 0x1>, !binary_field.elem<1, 0x1>) -> !binary_field.elem<1, 0x1>
      %3 = "binary_field.constant"() <{"value" = 87 : i8}> : () -> !binary_field.elem<8, 0x1b>
      %4 = "binary_field.constant"() <{"value" = 0x83 : i8}> : () -> !binary_field.elem<8, 0x1b>
      %5 = "binary_field.constant"() <{"value" = 0x8000000000000001 : i64}> : () -> !binary_field.elem<64, 0x1b>
      %6 = "binary_field.constant"() <{"value" = 1 : i1}> : () -> !binary_field.elem<1, 0x1>
      %7 = "binary_field.mul"(%a, %b) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
      %8 = "binary_field.mul"(%x, %x) : (!binary_field.elem<64, 0x1b>, !binary_field.elem<64, 0x1b>) -> !binary_field.elem<64, 0x1b>
      %9 = "binary_field.square"(%a) : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
      %10 = "binary_field.inv"(%x) : (!binary_field.elem<64, 0x1b>) -> !binary_field.elem<64, 0x1b>
      %11 = "binary_field.inv"(%y) : (!binary_field.elem<1, 0x1>) -> !binary_field.elem<1, 0x1>
      %12 = "binary_field.pow"(%a) <{"exponent" = 0 : ui64}> : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
      %13 = "binary_field.pow"(%x) <{"exponent" = 0xfffffffffffffffe : ui64}> : (!binary_field.elem<64, 0x1b>) -> !binary_field.elem<64, 0x1b>
      %14 = "binary_field.square"(%x) : (!binary_field.elem<64, 0x1b>) -> !binary_field.elem<64, 0x1b>
      %15 = "binary_field.pow"(%y) <{"exponent" = 3 : ui64}> : (!binary_field.elem<1, 0x1>) -> !binary_field.elem<1, 0x1>
      "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK:      "builtin.module"() ({
// CHECK-NEXT:   ^{{.*}}():
// CHECK-NEXT:     "func.func"() <{"function_type" = (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<64, 0x1b>, !binary_field.elem<1, 0x1>) -> (), "sym_name" = "main"}> ({
// CHECK-NEXT:       ^{{.*}}(%[[A:.*]] : !binary_field.elem<8, 0x1b>, %[[B:.*]] : !binary_field.elem<8, 0x1b>, %[[X:.*]] : !binary_field.elem<64, 0x1b>, %[[Y:.*]] : !binary_field.elem<1, 0x1>):
// CHECK-NEXT:         %{{.*}} = "binary_field.add"(%[[A]], %[[B]]) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
// CHECK-NEXT:         %{{.*}} = "binary_field.add"(%[[X]], %[[X]]) : (!binary_field.elem<64, 0x1b>, !binary_field.elem<64, 0x1b>) -> !binary_field.elem<64, 0x1b>
// CHECK-NEXT:         %{{.*}} = "binary_field.add"(%[[Y]], %[[Y]]) : (!binary_field.elem<1, 0x1>, !binary_field.elem<1, 0x1>) -> !binary_field.elem<1, 0x1>
// CHECK-NEXT:         %{{.*}} = "binary_field.constant"() <{"value" = 87 : i8}> : () -> !binary_field.elem<8, 0x1b>
// CHECK-NEXT:         %{{.*}} = "binary_field.constant"() <{"value" = -125 : i8}> : () -> !binary_field.elem<8, 0x1b>
// CHECK-NEXT:         %{{.*}} = "binary_field.constant"() <{"value" = -9223372036854775807 : i64}> : () -> !binary_field.elem<64, 0x1b>
// CHECK-NEXT:         %{{.*}} = "binary_field.constant"() <{"value" = true}> : () -> !binary_field.elem<1, 0x1>
// CHECK-NEXT:         %{{.*}} = "binary_field.mul"(%[[A]], %[[B]]) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
// CHECK-NEXT:         %{{.*}} = "binary_field.mul"(%[[X]], %[[X]]) : (!binary_field.elem<64, 0x1b>, !binary_field.elem<64, 0x1b>) -> !binary_field.elem<64, 0x1b>
// CHECK-NEXT:         %{{.*}} = "binary_field.square"(%[[A]]) : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
// CHECK-NEXT:         %{{.*}} = "binary_field.inv"(%[[X]]) : (!binary_field.elem<64, 0x1b>) -> !binary_field.elem<64, 0x1b>
// CHECK-NEXT:         %{{.*}} = "binary_field.inv"(%[[Y]]) : (!binary_field.elem<1, 0x1>) -> !binary_field.elem<1, 0x1>
// CHECK-NEXT:         %{{.*}} = "binary_field.pow"(%[[A]]) <{"exponent" = 0 : ui64}> : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
// CHECK-NEXT:         %{{.*}} = "binary_field.pow"(%[[X]]) <{"exponent" = 18446744073709551614 : ui64}> : (!binary_field.elem<64, 0x1b>) -> !binary_field.elem<64, 0x1b>
// CHECK-NEXT:         %{{.*}} = "binary_field.square"(%[[X]]) : (!binary_field.elem<64, 0x1b>) -> !binary_field.elem<64, 0x1b>
// CHECK-NEXT:         %{{.*}} = "binary_field.pow"(%[[Y]]) <{"exponent" = 3 : ui64}> : (!binary_field.elem<1, 0x1>) -> !binary_field.elem<1, 0x1>
// CHECK-NEXT:         "func.return"() : () -> ()
// CHECK-NEXT:     }) : () -> ()
// CHECK-NEXT: }) : () -> ()
