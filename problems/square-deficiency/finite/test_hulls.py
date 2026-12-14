"""Test the geometry logic using small inputs with exact edge contacts."""
from hulls import box, join, leaf, need


def main():
    rejected = 0

    def reject(f, *args):
        nonlocal rejected
        try:
            f(*args)
        except ValueError:
            rejected += 1
            return
        raise ValueError('bad geometry accepted')

    square = [0, 0, 5, 0, 1, 1, 1, 0, 0]
    tilted = [0, 0, 3, 4, 1, 1, 2, 3, 4]
    axis = leaf(5, [square])
    diag = leaf(5, [tilted])
    need(axis[0] == 1 and diag[0] == 2, 'counts')
    leaf(5, [tilted, [0, -5, *square[2:]], [17, 0, *square[2:]]])
    leaf(5, [square, [5, 0, *square[2:]]])
    leaf(5, [tilted, [6, 8, *tilted[2:]]])
    for index, value in [(2, 1), (3, 3), (4, 0), (5, -1), (6, True), (7, 2)]:
        bad = tilted.copy()
        bad[index] = value
        reject(leaf, 5, [bad])
    reject(leaf, 5, [square, square])
    reject(leaf, 5, [tilted, tilted])
    reject(leaf, 5, [tilted, square])
    reject(leaf, 5, [tilted, [0, -4, *square[2:]]])
    reject(leaf, 5, [tilted, [1, 0, *square[2:]]])
    identity = [0, 0, 0, 1, 0, 0, 1, 1]
    # Negative determinant, followed by an orthogonal rotation.
    mirror = [0, 2, 0, -1, 0, 0, 1, 1]
    pair = join([axis], [identity, mirror])
    rotate = [1, 3, 0, 0, 1, -1, 0, 1]
    wide = join([axis, pair], [identity, rotate])
    need(box([wide], [0, 4, 3, 7, 2])['N'] == 3, 'composed isometries')
    reject(join, [axis], [identity, identity])
    reject(join, [axis], [identity, [0, 3, 0, -2, 0, 0, 2, 2]])
    reject(join, [axis], [[1, *identity[1:]]])
    reject(join, [axis], [[0, 0, 0, 3, 4, 3, -4, 5]])
    reject(join, [axis], [[0, 0, 0, 1, 0, 0, 1, -1]])
    reject(join, [axis], [identity, [0, 1, 0, 3, 4, -4, 3, 5]])
    reject(box, [wide], [0, 4, 3, 8, 2])
    reject(box, [wide], [0, 4, 4, 7, 2])
    reject(box, [wide], [0, 3, 3, 5, 2])
    reject(box, [wide], [-1, 4, 3, 7, 2])
    print(rejected, 'malformed or inadmissible coordinate cases rejected')


if __name__ == '__main__':
    main()
