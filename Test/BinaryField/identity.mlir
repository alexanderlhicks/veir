// RUN: VEIR_ROUNDTRIP
// RUN: MLIR_UNREGISTERED_ROUNDTRIP

// The printer shows the `i8` and `i64` values with their top bit set as negative numbers, and
// `1 : i1` as `true`, as it does for `arith.constant`.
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
// CHECK-NEXT:         "func.return"() : () -> ()
// CHECK-NEXT:     }) : () -> ()
// CHECK-NEXT: }) : () -> ()
