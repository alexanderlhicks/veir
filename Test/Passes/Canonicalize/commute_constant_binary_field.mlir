// RUN: veir-opt %s -p=canonicalize | filecheck %s

// `binary_field.constant` is constant-like. `canonicalize` merges two equal constants of one type
// and keeps an equal constant of another type. It moves a constant operand of the commutative
// `binary_field.add` and `binary_field.mul` to the right.
"builtin.module"() ({
  "func.func"() <{function_type = (!binary_field.elem<8, 0x1b>) -> (), sym_name = "main"}> ({
    ^bb0(%x : !binary_field.elem<8, 0x1b>):
      // CHECK:      func.func @main(%[[X:.*]]: !binary_field.elem<8, 0x1b>) {
      %c = "binary_field.constant"() <{"value" = 5 : i8}> : () -> !binary_field.elem<8, 0x1b>
      %d = "binary_field.constant"() <{"value" = 5 : i8}> : () -> !binary_field.elem<8, 0x1b>
      %e = "binary_field.constant"() <{"value" = 5 : i8}> : () -> !binary_field.elem<8, 0x1d>
      // CHECK-NEXT: %[[C:.*]] = "binary_field.constant"() <{"value" = 5 : i8}> : () -> !binary_field.elem<8, 0x1b>
      // CHECK-NEXT: %[[E:.*]] = "binary_field.constant"() <{"value" = 5 : i8}> : () -> !binary_field.elem<8, 0x1d>
      %add = "binary_field.add"(%c, %x) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
      // CHECK-NEXT: %[[ADD:.*]] = "binary_field.add"(%[[X]], %[[C]])
      %mul = "binary_field.mul"(%d, %x) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
      // CHECK-NEXT: %[[MUL:.*]] = "binary_field.mul"(%[[X]], %[[C]])
      "test.test"(%add, %mul, %e) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1d>) -> ()
      // CHECK-NEXT: "test.test"(%[[ADD]], %[[MUL]], %[[E]])
      "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()
