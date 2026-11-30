using System;
using System.Collections.Generic;

public sealed class HalfCubeCheck
{
    private static readonly int[] Stock = { 8, 16, 4, 4, 4 };
    private const int Cells = 108;
    private const int Capacity = 4096;
    private readonly int[] left = new int[Capacity], right = new int[Capacity];
    private readonly int[] up = new int[Capacity], down = new int[Capacity];
    private readonly int[] column = new int[Capacity], row = new int[Capacity];
    private readonly int[] sizes = new int[Cells + 1];
    private readonly int[] rowType = new int[1024], rowCrossing = new int[1024];
    private readonly List<int> crossingTypes = new List<int>();
    private readonly Dictionary<(int stock, int seam), long> halves =
        new Dictionary<(int stock, int seam), long>();
    private int lastNode = Cells, lastRow = 0;
    private long configurations = 0;

    private HalfCubeCheck()
    {
        for (int c = 0; c <= Cells; c++)
        {
            left[c] = (c + Cells) % (Cells + 1);
            right[c] = (c + 1) % (Cells + 1);
            up[c] = down[c] = c;
        }
    }

    private void Add(List<int> cells, int paintType, bool crosses)
    {
        int first = lastNode + 1;
        rowType[++lastRow] = paintType;
        if (crosses)
        {
            rowCrossing[lastRow] = 1 << crossingTypes.Count;
            crossingTypes.Add(paintType);
        }
        foreach (int cell in cells)
        {
            int c = cell + 1, i = ++lastNode;
            row[i] = lastRow;
            column[i] = c;
            up[i] = up[c];
            down[i] = c;
            down[up[c]] = i;
            up[c] = i;
            sizes[c]++;
            left[i] = i - 1;
            right[i] = i + 1;
        }
        left[first] = lastNode;
        right[lastNode] = first;
    }

    private void GeneratePlacements()
    {
        for (int a = 1; a <= 3; a++)
        for (int b = 1; b <= 3; b++)
        {
            if (a == b) continue;
            int c = 6 - a - b;
            int[] length = { a, b, c };
            int inversions = (a > b ? 1 : 0) + (a > c ? 1 : 0) + (b > c ? 1 : 0);
            for (int x = 0; x <= 6 - a; x++)
            for (int y = 0; y <= 6 - b; y++)
            for (int z = 0; z < 3; z++)
            {
                int[] low = { x, y, z };
                int touched = 0;
                int sign = inversions % 2 == 0 ? 1 : -1;
                for (int axis = 0; axis < 3; axis++)
                {
                    if (low[axis] == 0 || low[axis] + length[axis] == 6)
                    {
                        touched |= 1 << length[axis];
                        if (low[axis] == 0) sign = -sign;
                    }
                }
                if ((touched & 8) == 0) continue;
                int paintType = touched == 8 ? 0 : touched == 12 ? 1 :
                    touched == 10 ? 2 : sign == 1 ? 3 : 4;
                var cells = new List<int>();
                for (int i = x; i < x + a; i++)
                for (int j = y; j < y + b; j++)
                for (int k = z; k < Math.Min(3, z + c); k++)
                    cells.Add(i + 6 * j + 36 * k);
                Add(cells, paintType, z + c > 3);
            }
        }
    }

    private void Cover(int c)
    {
        right[left[c]] = right[c];
        left[right[c]] = left[c];
        for (int i = down[c]; i != c; i = down[i])
        for (int j = right[i]; j != i; j = right[j])
        {
            down[up[j]] = down[j];
            up[down[j]] = up[j];
            sizes[column[j]]--;
        }
    }

    private void Uncover(int c)
    {
        for (int i = up[c]; i != c; i = up[i])
        for (int j = left[i]; j != i; j = left[j])
        {
            sizes[column[j]]++;
            down[up[j]] = j;
            up[down[j]] = j;
        }
        right[left[c]] = c;
        left[right[c]] = c;
    }

    private static int Quantity(int inventory, int type) => (inventory >> (5 * type)) & 31;

    private void Search(int inventory, int seam)
    {
        if (right[0] == 0)
        {
            configurations++;
            var key = (inventory, seam);
            halves.TryGetValue(key, out long previous);
            halves[key] = previous + 1;
            return;
        }
        int chosen = right[0];
        for (int c = right[chosen]; c != 0; c = right[c])
            if (sizes[c] < sizes[chosen]) chosen = c;
        if (sizes[chosen] == 0) return;
        Cover(chosen);
        for (int i = down[chosen]; i != chosen; i = down[i])
        {
            int type = rowType[row[i]];
            if (Quantity(inventory, type) == Stock[type]) continue;
            for (int j = right[i]; j != i; j = right[j]) Cover(column[j]);
            Search(inventory + (1 << (5 * type)), seam | rowCrossing[row[i]]);
            for (int j = left[i]; j != i; j = left[j]) Uncover(column[j]);
        }
        Uncover(chosen);
    }

    private long JoinHalves()
    {
        long total = 0;
        foreach (var lower in halves)
        {
            int seam = lower.Key.seam;
            int crossingInventory = 0;
            for (int i = 0; i < crossingTypes.Count; i++)
                if ((seam & (1 << i)) != 0)
                    crossingInventory += 1 << (5 * crossingTypes[i]);

            // Each crossing brick belongs to both half inventories. Reflecting
            // a half in the central plane exchanges the two corner types.
            int need = 0;
            bool possible = true;
            for (int type = 0; type < Stock.Length; type++)
            {
                int missing = Stock[type] - Quantity(lower.Key.stock, type) +
                    Quantity(crossingInventory, type);
                if (missing > Stock[type]) { possible = false; break; }
                int reflected = type == 3 ? 4 : type == 4 ? 3 : type;
                need |= missing << (5 * reflected);
            }
            if (possible && halves.TryGetValue((need, seam), out long partners))
                total = checked(total + checked(lower.Value * partners));
        }
        return total;
    }

    public static string Run()
    {
        var check = new HalfCubeCheck();
        check.GeneratePlacements();
        check.Search(0, 0);
        long result = check.JoinHalves();
        if (result != 30759257448L || check.halves.Count != 56409 ||
            check.configurations != 17096702 || check.crossingTypes.Count != 24)
            throw new InvalidOperationException("Half-cube verification failed.");
        return String.Format("{0:N0} half covers, {1:N0} inventory/seam states, {2:N0} full patterns",
            check.configurations, check.halves.Count, result);
    }
}
