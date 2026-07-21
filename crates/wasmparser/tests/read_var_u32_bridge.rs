use wasmparser::{BinaryReader, Operator, OperatorsReader};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DecodeOutcome {
    Ok(u32, usize),
    Eof(usize),
    TooLong(usize),
    TooLarge(usize),
}

fn decode_var_u32_model(bytes: &[u8]) -> DecodeOutcome {
    let Some(&b0) = bytes.first() else {
        return DecodeOutcome::Eof(0);
    };
    if (b0 & 0x80) == 0 {
        return DecodeOutcome::Ok(u32::from(b0), 1);
    }

    let Some(&b1) = bytes.get(1) else {
        return DecodeOutcome::Eof(1);
    };
    let value2 = u32::from(b0 & 0x7f) | (u32::from(b1 & 0x7f) << 7);
    if (b1 & 0x80) == 0 {
        return DecodeOutcome::Ok(value2, 2);
    }

    let Some(&b2) = bytes.get(2) else {
        return DecodeOutcome::Eof(2);
    };
    let value3 = value2 | (u32::from(b2 & 0x7f) << 14);
    if (b2 & 0x80) == 0 {
        return DecodeOutcome::Ok(value3, 3);
    }

    let Some(&b3) = bytes.get(3) else {
        return DecodeOutcome::Eof(3);
    };
    let value4 = value3 | (u32::from(b3 & 0x7f) << 21);
    if (b3 & 0x80) == 0 {
        return DecodeOutcome::Ok(value4, 4);
    }

    let Some(&b4) = bytes.get(4) else {
        return DecodeOutcome::Eof(4);
    };
    if b4 < 16 {
        return DecodeOutcome::Ok(value4 | (u32::from(b4) << 28), 5);
    }
    if (b4 & 0x80) != 0 {
        DecodeOutcome::TooLong(5)
    } else {
        DecodeOutcome::TooLarge(5)
    }
}

fn assert_binary_reader_case(bytes: &[u8], original_offset: usize) {
    let expected = decode_var_u32_model(bytes);
    let mut reader = BinaryReader::new(bytes, original_offset);

    match (expected, reader.read_var_u32()) {
        (DecodeOutcome::Ok(expected_value, consumed), Ok(actual_value)) => {
            assert_eq!(actual_value, expected_value);
            assert_eq!(reader.current_position(), consumed);
        }
        (DecodeOutcome::Eof(consumed), Err(err)) => {
            assert_eq!(reader.current_position(), consumed);
            assert_eq!(err.message(), "unexpected end-of-file");
            assert_eq!(err.offset(), original_offset + consumed);
        }
        (DecodeOutcome::TooLong(consumed), Err(err)) => {
            assert_eq!(reader.current_position(), consumed);
            assert_eq!(
                err.message(),
                "invalid var_u32: integer representation too long"
            );
            assert_eq!(err.offset(), original_offset + consumed - 1);
        }
        (DecodeOutcome::TooLarge(consumed), Err(err)) => {
            assert_eq!(reader.current_position(), consumed);
            assert_eq!(err.message(), "invalid var_u32: integer too large");
            assert_eq!(err.offset(), original_offset + consumed - 1);
        }
        (expected, actual) => panic!("expected {expected:?}, got {actual:?} for {bytes:02x?}"),
    }
}

fn assert_operator_local_get_case(immediate: &[u8]) {
    let expected = decode_var_u32_model(immediate);
    let mut bytes = Vec::with_capacity(immediate.len() + 1);
    bytes.push(0x20);
    bytes.extend_from_slice(immediate);

    let mut reader = OperatorsReader::new(BinaryReader::new(&bytes, 0));
    match (expected, reader.read()) {
        (DecodeOutcome::Ok(expected_value, consumed), Ok(Operator::LocalGet { local_index })) => {
            assert_eq!(local_index, expected_value);
            assert_eq!(reader.original_position(), 1 + consumed);
        }
        (DecodeOutcome::Eof(consumed), Err(err)) => {
            assert_eq!(reader.original_position(), 1 + consumed);
            assert_eq!(err.message(), "unexpected end-of-file");
            assert_eq!(err.offset(), 1 + consumed);
        }
        (DecodeOutcome::TooLong(consumed), Err(err)) => {
            assert_eq!(reader.original_position(), 1 + consumed);
            assert_eq!(
                err.message(),
                "invalid var_u32: integer representation too long"
            );
            assert_eq!(err.offset(), consumed);
        }
        (DecodeOutcome::TooLarge(consumed), Err(err)) => {
            assert_eq!(reader.original_position(), 1 + consumed);
            assert_eq!(err.message(), "invalid var_u32: integer too large");
            assert_eq!(err.offset(), consumed);
        }
        (DecodeOutcome::Ok(_, _), Ok(other)) => {
            panic!("expected local.get, got {other:?} for {immediate:02x?}");
        }
        (expected, actual) => panic!("expected {expected:?}, got {actual:?} for {immediate:02x?}"),
    }
}

#[test]
fn binary_reader_matches_model_on_bounded_corpus() {
    assert_binary_reader_case(&[], 0);
    for b0 in u8::MIN..=u8::MAX {
        assert_binary_reader_case(&[b0], 0);
        if (b0 & 0x80) == 0 {
            continue;
        }
        for b1 in u8::MIN..=u8::MAX {
            assert_binary_reader_case(&[b0, b1], 0);
            if (b1 & 0x80) == 0 {
                continue;
            }
            for b2 in u8::MIN..=u8::MAX {
                assert_binary_reader_case(&[b0, b1, b2], 0);
            }
        }
    }

    const CONTINUING: [u8; 3] = [0x80, 0x81, 0xff];
    for &b0 in &CONTINUING {
        for &b1 in &CONTINUING {
            for &b2 in &CONTINUING {
                for b3 in u8::MIN..=u8::MAX {
                    assert_binary_reader_case(&[b0, b1, b2, b3], 0);
                    if (b3 & 0x80) == 0 {
                        continue;
                    }
                    for b4 in u8::MIN..=u8::MAX {
                        assert_binary_reader_case(&[b0, b1, b2, b3, b4], 0);
                    }
                }
            }
        }
    }
}

#[test]
fn binary_reader_offsets_respect_original_offset() {
    for immediate in [
        &[0x80][..],
        &[0x80, 0x80][..],
        &[0x80, 0x80, 0x80, 0x80, 0x10][..],
        &[0x80, 0x80, 0x80, 0x80, 0x80][..],
        &[0xff, 0xff, 0xff, 0xff, 0x0f][..],
    ] {
        assert_binary_reader_case(immediate, 17);
    }
}

#[test]
fn operators_reader_local_get_bridge_uses_same_decoder() {
    for immediate in [
        &[0x00][..],
        &[0x7f][..],
        &[0x80, 0x01][..],
        &[0x80, 0x80, 0x80, 0x01][..],
        &[0xff, 0xff, 0xff, 0xff, 0x0f][..],
        &[0x80][..],
        &[0x80, 0x80, 0x80, 0x80][..],
        &[0x80, 0x80, 0x80, 0x80, 0x10][..],
        &[0x80, 0x80, 0x80, 0x80, 0x80][..],
    ] {
        assert_operator_local_get_case(immediate);
    }
}
